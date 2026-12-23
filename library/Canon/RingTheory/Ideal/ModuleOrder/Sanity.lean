import Canon.RingTheory.Ideal.ModuleOrder
import Canon.Lemmas.RingTheory.ModuleOrder
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

universe u v

namespace ModuleOrderSanity

open Matrix
  Polynomial

/-- A surjection `Rⁿ ↠ M` bounds the Fitting ideal below. -/
theorem fittingIdealOf_le {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M]
    [Module R M] {n : ℕ} (π : (Fin n → R) →ₗ[R] M) (hπ : Function.Surjective π) :
    Module.fittingIdealOf π ≤ Module.fittingIdeal R M :=
  le_iSup_of_le n (le_iSup_of_le π (le_iSup_of_le hπ le_rfl))

/-- A module that is not finitely generated has Fitting ideal `0`. -/
theorem fittingIdeal_eq_bot_of_not_finite {R : Type u} {M : Type v} [CommRing R]
    [AddCommGroup M] [Module R M] (h : ¬ Module.Finite R M) : Module.fittingIdeal R M = ⊥ :=
  eq_bot_iff.2 (iSup_le fun _ => iSup_le fun π => iSup_le fun hπ =>
    (h (Module.Finite.of_surjective π hπ)).elim)

/-- The zero module has Fitting ideal `R`. -/
theorem fittingIdeal_punit (R : Type u) [CommRing R] :
    Module.fittingIdeal R PUnit.{v + 1} = ⊤ := by
  have hπ : Function.Surjective (0 : (Fin 0 → R) →ₗ[R] PUnit.{v + 1}) := fun _ => ⟨0, rfl⟩
  exact (Ideal.eq_top_iff_one _).2 (fittingIdealOf_le _ hπ
    (Ideal.subset_span ⟨fun i => i.elim0, fun i => i.elim0, det_isEmpty⟩))

/-- A non-trivial domain has Fitting ideal `0` over itself. -/
theorem fittingIdeal_self (R : Type u) [CommRing R] [IsDomain R] :
    Module.fittingIdeal R R = ⊥ := by
  refine eq_bot_iff.2 (iSup_le fun n => iSup_le fun π => iSup_le fun hπ => Ideal.span_le.2 ?_)
  rintro _ ⟨v, hv, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_bot]
  refine Matrix.exists_mulVec_eq_zero_iff.1
    ⟨fun j => π fun k => if j = k then 1 else 0, fun h0 => ?_, ?_⟩
  · have hw : ∀ j, π (fun k => if j = k then (1 : R) else 0) = 0 := fun j => congrFun h0 j
    obtain ⟨x, hx⟩ := hπ 1
    have h1 := LinearMap.pi_apply_eq_sum_univ π x
    rw [hx, Finset.sum_eq_zero fun j _ => by rw [hw j, smul_zero]] at h1
    exact one_ne_zero h1
  · funext i
    have h := LinearMap.pi_apply_eq_sum_univ π (v i)
    rw [hv i] at h
    simpa only [Matrix.mulVec, dotProduct, of_apply, smul_eq_mul, Pi.zero_apply] using h.symm

/-- For `π : ℤⁿ ↠ M` and `vᵢ ∈ ker π`, the cardinality of `M` divides `det(v)`: the
rows span a sublattice of `ker π`, whose index `|M|` divides `|det(v)|`. -/
theorem card_dvd_det {M : Type v} [AddCommGroup M] {n : ℕ} (π : (Fin n → ℤ) →ₗ[ℤ] M)
    (hπ : Function.Surjective π) (v : Fin n → Fin n → ℤ) (hv : ∀ i, π (v i) = 0) :
    (Nat.card M : ℤ) ∣ (Matrix.of v).det := by
  by_cases h0 : (Matrix.of v).det = 0
  · rw [h0]; exact dvd_zero _
  let f := Matrix.toLin' (Matrix.of v)ᵀ
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra hne
    exact h0 (by rw [← det_transpose]; exact exists_mulVec_eq_zero_iff.1 ⟨x, hne, hx⟩)
  have hH : (LinearMap.range f).toAddSubgroup ≤ (π.toAddMonoidHom).ker := by
    rintro _ ⟨x, rfl⟩
    change π (f x) = 0
    have hfx : f x = ∑ i, x i • v i := by
      funext j
      simp only [f, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, transpose_apply, of_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hfx, map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_smul, hv i, smul_zero]
  have hdet := Submodule.natAbs_det_equiv (LinearMap.range f) (LinearEquiv.ofInjective f hf)
  have hcomp : (LinearMap.range f).subtype ∘ₗ
      AddMonoidHom.toIntLinearMap ((LinearEquiv.ofInjective f hf : _ ≃ₗ[ℤ] _) :
        (Fin n → ℤ) →+ LinearMap.range f) = f := LinearMap.ext fun _ => rfl
  rw [hcomp, LinearMap.det_toLin', det_transpose] at hdet
  have hidx := AddSubgroup.relIndex_mul_index hH
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 hπ, AddSubgroup.card_top] at hidx
  have hc : (Matrix.of v).det.natAbs = (LinearMap.range f).toAddSubgroup.index := hdet
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, hc, ← hidx]
  exact Dvd.intro_left _ rfl

/-- `Fitt_ℤ((ℤ/2)²) = (4)`. -/
theorem fittingIdeal_int_zmod_two_sq :
    Module.fittingIdeal ℤ (ZMod 2 × ZMod 2) = Ideal.span {4} := by
  apply le_antisymm
  · refine iSup_le fun n => iSup_le fun π => iSup_le fun hπ => Ideal.span_le.2 ?_
    rintro _ ⟨v, hv, rfl⟩
    have h4 : (Nat.card (ZMod 2 × ZMod 2) : ℤ) = 4 := by
      rw [Nat.card_eq_fintype_card]; rfl
    exact Ideal.mem_span_singleton.2 (h4 ▸ card_dvd_det π hπ v hv)
  · let c : (Fin 2 → ℤ) →ₗ[ℤ] Fin 2 → ZMod 2 :=
      LinearMap.pi fun i => (Int.castAddHom (ZMod 2)).toIntLinearMap ∘ₗ LinearMap.proj i
    let π : (Fin 2 → ℤ) →ₗ[ℤ] ZMod 2 × ZMod 2 :=
      (LinearMap.proj 0 ∘ₗ c).prod (LinearMap.proj 1 ∘ₗ c)
    have hπ : Function.Surjective π := fun y => ⟨![(y.1.val : ℤ), (y.2.val : ℤ)], by
      change ((((y.1.val : ℕ) : ℤ) : ZMod 2), (((y.2.val : ℕ) : ℤ) : ZMod 2)) = y
      rw [Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]⟩
    rw [Ideal.span_le, Set.singleton_subset_iff]
    refine fittingIdealOf_le π hπ (Ideal.subset_span ⟨![![2, 0], ![0, 2]], fun i => ?_, ?_⟩)
    · fin_cases i <;> rfl
    · rw [det_fin_two_of]; rfl

/-- The presentation `ℤ² → ℤ² → ℤ/2 × ℤ/4 → 0`: `x ↦ (x₀ mod 2, x₁ mod 4)`. -/
def presentationTwoFour : (Fin 2 → ℤ) →ₗ[ℤ] ZMod 2 × ZMod 4 :=
  ((Int.castAddHom (ZMod 2)).toIntLinearMap ∘ₗ LinearMap.proj 0).prod
    ((Int.castAddHom (ZMod 4)).toIntLinearMap ∘ₗ LinearMap.proj 1)

theorem presentationTwoFour_apply (x : Fin 2 → ℤ) :
    presentationTwoFour x = ((x 0 : ZMod 2), (x 1 : ZMod 4)) := rfl

theorem presentationTwoFour_surjective : Function.Surjective presentationTwoFour := fun y =>
  ⟨![(y.1.val : ℤ), (y.2.val : ℤ)], by
    rw [presentationTwoFour_apply]
    change ((((y.1.val : ℕ) : ℤ) : ZMod 2), (((y.2.val : ℕ) : ℤ) : ZMod 4)) = y
    rw [Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]⟩

/-- `Fitt_ℤ(ℤ/2 × ℤ/4) = (8)`. -/
theorem fittingIdeal_int_zmod_two_zmod_four :
    Module.fittingIdeal ℤ (ZMod 2 × ZMod 4) = Ideal.span {8} := by
  apply le_antisymm
  · refine iSup_le fun n => iSup_le fun π => iSup_le fun hπ => Ideal.span_le.2 ?_
    rintro _ ⟨v, hv, rfl⟩
    have h8 : (Nat.card (ZMod 2 × ZMod 4) : ℤ) = 8 := by
      rw [Nat.card_eq_fintype_card]; rfl
    exact Ideal.mem_span_singleton.2 (h8 ▸ card_dvd_det π hπ v hv)
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    refine fittingIdealOf_le _ presentationTwoFour_surjective
      (Ideal.subset_span ⟨![![2, 0], ![0, 4]], fun i => ?_, ?_⟩)
    · fin_cases i <;> rfl
    · rw [det_fin_two_of]; rfl

/-- For `π : Rⁿ → M` and `vᵢ ∈ ker π`, the determinant `det(v)` kills every `π y`:
`det(v) • y = y · adj(v) · v` is a combination of the `vᵢ`. -/
theorem det_smul_eq_zero {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
    {n : ℕ} (π : (Fin n → R) →ₗ[R] M) (v : Fin n → Fin n → R) (hv : ∀ i, π (v i) = 0)
    (y : Fin n → R) : (Matrix.of v).det • π y = 0 := by
  have hsum : ∀ w : Fin n → R, Matrix.vecMul w (Matrix.of v) = ∑ i, w i • v i := fun w => by
    funext k
    simp only [Matrix.vecMul, dotProduct, of_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
  have hy : Matrix.vecMul y ((Matrix.of v).adjugate * Matrix.of v) = (Matrix.of v).det • y := by
    rw [Matrix.adjugate_mul, Matrix.vecMul_smul, Matrix.vecMul_one]
  rw [← map_smul, ← hy, ← Matrix.vecMul_vecMul, hsum, map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_smul, hv i, smul_zero]

/-- The Fitting ideal of a cyclic module: `Fitt(R/I) = I` over any commutative ring, for every
ideal `I`; so `Fitt(ℤ[X]/(2, X)) = (2, X)`. -/
theorem fittingIdeal_quotient {R : Type u} [CommRing R] (I : Ideal R) :
    Module.fittingIdeal R (R ⧸ I) = I := by
  apply le_antisymm
  · refine iSup_le fun n => iSup_le fun π => iSup_le fun hπ => Ideal.span_le.2 ?_
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨y, hy⟩ := hπ (Submodule.Quotient.mk 1)
    have h0 := det_smul_eq_zero π v hv y
    rw [hy, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul,
      mul_one] at h0
    exact h0
  · let π : (Fin 1 → R) →ₗ[R] R ⧸ I := I.mkQ ∘ₗ LinearMap.proj 0
    have hπ : Function.Surjective π := fun y => by
      obtain ⟨x, rfl⟩ := I.mkQ_surjective y
      exact ⟨fun _ => x, rfl⟩
    intro f hf
    exact fittingIdealOf_le π hπ (Ideal.subset_span ⟨fun _ _ => f,
      fun _ => (Submodule.Quotient.mk_eq_zero _).2 hf, by rw [det_unique]; rfl⟩)

/-- A finitely generated module over a domain whose Fitting ideal is `(f)` has exactly the
associates of `f` as orders. -/
theorem isOrder_iff_of_fittingIdeal_eq {R : Type u} {M : Type v} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] {f : R}
    (hF : Module.fittingIdeal R M = Ideal.span {f}) (d : R) :
    Module.IsOrder R M d ↔ Associated d f := by
  rw [← Ideal.span_singleton_eq_span_singleton]
  constructor
  · intro h
    exact le_antisymm (h.2.2.2 ⟨⟨⟨f, rfl⟩⟩, hF.le⟩) (hF ▸ h.2.2.1.2)
  · intro h
    refine ⟨inferInstance, inferInstance, ⟨⟨⟨d, rfl⟩⟩, h ▸ hF.le⟩, fun J hJ => ?_⟩
    rw [h, ← hF]
    exact hJ.2

end ModuleOrderSanity

section Rows

open Matrix
  Polynomial

/-- Any two orders of the same module are associated, since both generate the same principal
ideal. The domain hypothesis comes from the definition of `Module.IsOrder`.
Catalogue: qt-def-order-of-a-finitely-generated-module. -/
theorem Module.IsOrder.associated {R : Type u} {M : Type v} [CommRing R]
    [AddCommGroup M] [Module R M] {d d' : R} (h : Module.IsOrder R M d)
    (h' : Module.IsOrder R M d') : Associated d d' := by
  have := h.1
  exact Ideal.span_singleton_eq_span_singleton.1 (h.2.2.unique h'.2.2)

/-- A module with an order `d` is torsion if and only if `d ≠ 0`. The domain hypothesis and
finite generation come from the definition; neither UFD nor Noetherian is used. Without the
finite-generation clause it is false (`ℕ →₀ ℤ/2` would be torsion with order `0`).
See more: Friedl–Vidussi, A survey of twisted Alexander polynomials, §2.3 (prose, pdf p. 6).
Catalogue: qt-def-order-of-a-finitely-generated-module. -/
theorem Module.IsOrder.isTorsion_iff_ne_zero {R : Type u} {M : Type v} [CommRing R]
    [AddCommGroup M] [Module R M] {d : R} (h : Module.IsOrder R M d) :
    Module.IsTorsion R M ↔ d ≠ 0 := by
  obtain ⟨hD, hM, hL⟩ := h
  constructor
  · rintro hT rfl
    obtain ⟨a, ha, ha0⟩ := Submodule.annihilator_top_inter_nonZeroDivisors hT
    obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' R M
    have hmem : a ^ n ∈ Module.fittingIdeal R M := by
      refine ModuleOrderSanity.fittingIdealOf_le π hπ
        (Ideal.subset_span ⟨fun i => a • Pi.single i 1, fun i => ?_, ?_⟩)
      · rw [map_smul]
        exact Submodule.mem_annihilator.1 ha _ Submodule.mem_top
      · have : (Matrix.of fun i : Fin n => a • (Pi.single i 1 : Fin n → R)) =
            Matrix.diagonal fun _ => a := by
          ext i j
          rw [of_apply, Pi.smul_apply, Pi.single_apply, diagonal_apply, smul_eq_mul]
          by_cases hij : i = j
          · rw [if_pos hij.symm, if_pos hij, mul_one]
          · rw [if_neg (Ne.symm hij), if_neg hij, mul_zero]
        rw [this, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h0 := hL.1.2 hmem
    rw [Ideal.span_singleton_eq_bot.2 rfl, Ideal.mem_bot] at h0
    exact pow_ne_zero n (nonZeroDivisors.ne_zero ha0) h0
  · intro hd
    have hF : Module.fittingIdeal R M ≠ ⊥ := fun hF =>
      hd (Ideal.span_singleton_eq_bot.1 (le_bot_iff.1 (hL.2 ⟨bot_isPrincipal, hF.le⟩)))
    have : ∃ (n : ℕ) (π : (Fin n → R) →ₗ[R] M) (_ : Function.Surjective π)
        (v : Fin n → Fin n → R), (∀ i, π (v i) = 0) ∧ (Matrix.of v).det ≠ 0 := by
      by_contra hcon
      refine hF (eq_bot_iff.2 (iSup_le fun n => iSup_le fun π => iSup_le fun hπ =>
        Ideal.span_le.2 ?_))
      rintro _ ⟨v, hv, rfl⟩
      by_contra hne
      exact hcon ⟨n, π, hπ, v, hv, hne⟩
    obtain ⟨n, π, hπ, v, hv, hdet⟩ := this
    intro x
    obtain ⟨y, rfl⟩ := hπ x
    exact ⟨⟨(Matrix.of v).det, mem_nonZeroDivisors_of_ne_zero hdet⟩,
      ModuleOrderSanity.det_smul_eq_zero π v hv y⟩

/-- `E_0` on a presentation, the easy half in general: if the columns of `A` (an `n × m` matrix)
lie in the kernel of a surjection `π : Rⁿ ↠ M`, the ideal of `n × n` minors of `A` lies in the
Fitting ideal of `M`. A minor is `det` of the columns `f 0, …, f (n-1)` of `A`.
Catalogue: qt-def-order-of-a-finitely-generated-module. -/
theorem Module.span_minors_le_fittingIdeal {R : Type u} {M : Type v} [CommRing R]
    [AddCommGroup M] [Module R M] {n m : ℕ} (π : (Fin n → R) →ₗ[R] M)
    (hπ : Function.Surjective π) (A : Matrix (Fin n) (Fin m) R)
    (hA : ∀ j, π (fun i => A i j) = 0) :
    Ideal.span {x | ∃ f : Fin n → Fin m, (A.submatrix id f).det = x} ≤
      Module.fittingIdeal R M := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨f, rfl⟩
  refine ModuleOrderSanity.fittingIdealOf_le π hπ
    (Ideal.subset_span ⟨fun i k => A k (f i), fun i => hA (f i), ?_⟩)
  rw [← det_transpose]
  rfl

/-- `E_0` on a presentation, computed: `ℤ² → ℤ² → ℤ/2 × ℤ/4 → 0`, with matrix `diag(2, 4)`, is a
presentation (surjective, and the kernel is the column span of the matrix), and the Fitting ideal
is the ideal of its `2 × 2` minors, which is `(8)`.
Catalogue: qt-def-order-of-a-finitely-generated-module. -/
theorem fittingIdeal_int_zmod_two_zmod_four_eq_minors :
    ∃ π : (Fin 2 → ℤ) →ₗ[ℤ] ZMod 2 × ZMod 4, Function.Surjective π ∧
      LinearMap.range (Matrix.toLin' !![(2 : ℤ), 0; 0, 4]) = LinearMap.ker π ∧
      Module.fittingIdeal ℤ (ZMod 2 × ZMod 4) =
        Ideal.span {x | ∃ f : Fin 2 → Fin 2, (!![(2 : ℤ), 0; 0, 4].submatrix id f).det = x} ∧
      Ideal.span {x | ∃ f : Fin 2 → Fin 2, (!![(2 : ℤ), 0; 0, 4].submatrix id f).det = x} =
        Ideal.span {8} := by
  have hmin : Ideal.span {x | ∃ f : Fin 2 → Fin 2,
      (!![(2 : ℤ), 0; 0, 4].submatrix id f).det = x} = Ideal.span {8} := by
    apply le_antisymm
    · refine Ideal.span_le.2 ?_
      rintro _ ⟨f, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_span_singleton, det_fin_two]
      simp only [submatrix_apply, id]
      generalize f 0 = a
      generalize f 1 = b
      fin_cases a <;> fin_cases b <;> decide
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.subset_span ⟨id, by rw [submatrix_id_id, det_fin_two_of]; rfl⟩
  refine ⟨ModuleOrderSanity.presentationTwoFour,
    ModuleOrderSanity.presentationTwoFour_surjective, ?_, ?_, hmin⟩
  · have key : ∀ c : Fin 2 → ℤ, Matrix.toLin' !![(2 : ℤ), 0; 0, 4] c 0 = 2 * c 0 ∧
        Matrix.toLin' !![(2 : ℤ), 0; 0, 4] c 1 = 4 * c 1 := fun c => by
      simp only [toLin'_apply, mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val_zero,
        cons_val_one, zero_mul, add_zero, zero_add]
      exact ⟨trivial, trivial⟩
    ext x
    rw [LinearMap.mem_range, LinearMap.mem_ker, ModuleOrderSanity.presentationTwoFour_apply]
    constructor
    · rintro ⟨c, rfl⟩
      rw [(key c).1, (key c).2]
      change (((2 * c 0 : ℤ) : ZMod 2), ((4 * c 1 : ℤ) : ZMod 4)) = ((0 : ZMod 2), (0 : ZMod 4))
      rw [Prod.mk.injEq, ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨⟨c 0, rfl⟩, ⟨c 1, rfl⟩⟩
    · intro hx
      change ((x 0 : ZMod 2), (x 1 : ZMod 4)) = ((0 : ZMod 2), (0 : ZMod 4)) at hx
      rw [Prod.mk.injEq, ZMod.intCast_zmod_eq_zero_iff_dvd,
        ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hx
      refine ⟨![a, b], ?_⟩
      refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
      · rw [(key _).1, ha]; rfl
      · rw [(key _).2, hb]; rfl
  · rw [hmin]
    exact ModuleOrderSanity.fittingIdeal_int_zmod_two_zmod_four

/-- A computed order of a module that is not cyclic: `ord(ℤ/2 × ℤ/4) = 8` over `ℤ`, and the orders
are exactly `8` and `-8` (the unit multiples of `8`).
Catalogue: qt-def-order-of-a-finitely-generated-module. -/
theorem isOrder_int_zmod_two_zmod_four_iff (d : ℤ) :
    Module.IsOrder ℤ (ZMod 2 × ZMod 4) d ↔ d = 8 ∨ d = -8 := by
  rw [ModuleOrderSanity.isOrder_iff_of_fittingIdeal_eq
    ModuleOrderSanity.fittingIdeal_int_zmod_two_zmod_four, Int.associated_iff]

/-- The order of a cyclic module: over a domain, the orders of `R/(f)` are the associates of `f`.
Catalogue: qt-def-order-of-a-finitely-generated-module. -/
theorem Module.IsOrder.quotient_span_singleton_iff {R : Type u} [CommRing R] [IsDomain R]
    (f d : R) : Module.IsOrder R (R ⧸ Ideal.span {f}) d ↔ Associated d f :=
  ModuleOrderSanity.isOrder_iff_of_fittingIdeal_eq
    (ModuleOrderSanity.fittingIdeal_quotient (Ideal.span {f})) d

/-- An instance for cyclic modules, of the literature's kind: over `ℚ[t^{±1}]`, the orders of the
cyclic module
`ℚ[t^{±1}]/(t² - 3t + 1)` are the unit multiples of `t² - 3t + 1`, the Alexander polynomial of
the figure-eight knot.
Catalogue: qt-def-order-of-a-finitely-generated-module. -/
theorem isOrder_laurent_figure_eight_iff (d : LaurentPolynomial ℚ) :
    Module.IsOrder (LaurentPolynomial ℚ) (LaurentPolynomial ℚ ⧸
        Ideal.span {(LaurentPolynomial.T 2 - 3 * LaurentPolynomial.T 1 + 1 :
          LaurentPolynomial ℚ)}) d ↔
      Associated d (LaurentPolynomial.T 2 - 3 * LaurentPolynomial.T 1 + 1) :=
  Module.IsOrder.quotient_span_singleton_iff _ d

/-- Degenerate cases: the zero module over a domain has order `1`. A non-trivial domain `R` is
not torsion over itself: it has order `0`, and `1` is not an order.
Catalogue: qt-def-order-of-a-finitely-generated-module. -/
theorem isOrder_punit_one_and_isOrder_self_zero (R : Type u) [CommRing R] [IsDomain R] :
    Module.IsOrder R PUnit.{v + 1} 1 ∧ Module.IsOrder R R 0 ∧ ¬ Module.IsOrder R R 1 := by
  have h0 : Module.IsOrder R R 0 :=
    (ModuleOrderSanity.isOrder_iff_of_fittingIdeal_eq (f := 0)
      (by rw [ModuleOrderSanity.fittingIdeal_self, Ideal.span_singleton_eq_bot.2 rfl]) 0).2
      (Associated.refl 0)
  refine ⟨?_, h0, fun h1 => ?_⟩
  · exact (ModuleOrderSanity.isOrder_iff_of_fittingIdeal_eq (f := 1)
      (by rw [ModuleOrderSanity.fittingIdeal_punit, Ideal.span_singleton_one]) 1).2
      (Associated.refl 1)
  · have := Module.IsOrder.associated h1 h0
    exact one_ne_zero (this.eq_zero_iff.2 rfl)

/-- A non-cyclic module: `(ℤ/2)²` over `ℤ` has order `4`; its annihilator's generator `2` is not
an order, and neither is `1`.
Catalogue: qt-def-order-of-a-finitely-generated-module. -/
theorem isOrder_int_zmod_two_sq :
    Module.IsOrder ℤ (ZMod 2 × ZMod 2) 4 ∧ ¬ Module.IsOrder ℤ (ZMod 2 × ZMod 2) 2 ∧
      ¬ Module.IsOrder ℤ (ZMod 2 × ZMod 2) 1 := by
  have h4 : Module.IsOrder ℤ (ZMod 2 × ZMod 2) 4 := by
    rw [Module.IsOrder, ModuleOrderSanity.fittingIdeal_int_zmod_two_sq]
    exact ⟨inferInstance, inferInstance, ⟨⟨⟨4, rfl⟩⟩, le_rfl⟩, fun _ hJ => hJ.2⟩
  refine ⟨h4, fun h2 => ?_, fun h1 => ?_⟩
  · have hle := h2.2.2.2 h4.2.2.1
    rw [Ideal.span_singleton_le_span_singleton] at hle
    omega
  · have hle := h1.2.2.2 h4.2.2.1
    rw [Ideal.span_singleton_le_span_singleton] at hle
    omega

/-- A non-principal Fitting ideal: over `ℤ[X]`, the module `ℤ[X]/(2, X)` has order `1`. Its
Fitting ideal `(2, X)` is not principal; the only principal ideal containing it is `ℤ[X]`.
Catalogue: qt-def-order-of-a-finitely-generated-module. -/
theorem isOrder_polynomial_int_quotient_one :
    Module.IsOrder ℤ[X] (ℤ[X] ⧸ Ideal.span {(C 2 : ℤ[X]), X}) 1 := by
  set I : Ideal ℤ[X] := Ideal.span {(C 2 : ℤ[X]), X} with hI
  let π : (Fin 1 → ℤ[X]) →ₗ[ℤ[X]] ℤ[X] ⧸ I := I.mkQ ∘ₗ LinearMap.proj 0
  have hπ : Function.Surjective π := fun y => by
    obtain ⟨x, rfl⟩ := I.mkQ_surjective y
    exact ⟨fun _ => x, rfl⟩
  have hmem : ∀ p ∈ I, p ∈ Module.fittingIdeal ℤ[X] (ℤ[X] ⧸ I) := fun p hp =>
    ModuleOrderSanity.fittingIdealOf_le π hπ (Ideal.subset_span ⟨fun _ _ => p,
      fun _ => (Submodule.Quotient.mk_eq_zero I).2 hp, by rw [det_unique]; rfl⟩)
  rw [Module.IsOrder, Ideal.span_singleton_one]
  refine ⟨inferInstance, inferInstance, ⟨⟨⟨1, Ideal.span_singleton_one.symm⟩⟩, le_top⟩,
    fun J ⟨hJp, hJ⟩ => ?_⟩
  obtain ⟨⟨g, hg⟩⟩ := hJp
  have hdvd : ∀ p ∈ I, g ∣ p := fun p hp => by
    have h := hJ (hmem p hp)
    rw [hg, Submodule.mem_span_singleton] at h
    obtain ⟨a, ha⟩ := h
    exact Dvd.intro_left a (by rw [← smul_eq_mul, ha])
  have h2 := hdvd _ (Ideal.subset_span (Set.mem_insert _ _))
  have hX := hdvd _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  have hdeg : g.natDegree = 0 := by
    have h := natDegree_le_of_dvd h2 (C_ne_zero.2 two_ne_zero)
    rwa [natDegree_C, Nat.le_zero] at h
  rw [eq_C_of_natDegree_eq_zero hdeg] at hX hg
  have h1 := (C_dvd_iff_dvd_coeff _ _).1 hX 1
  rw [coeff_X_one] at h1
  have hu : IsUnit (C (g.coeff 0)) := isUnit_C.2 (isUnit_of_dvd_one h1)
  rw [hg]
  exact (Ideal.span_singleton_eq_top.2 hu).ge

/-- A module that is not finitely generated has no order: the free `ℤ`-module `ℕ →₀ ℤ` of
countably infinite rank.
Catalogue: qt-def-order-of-a-finitely-generated-module. -/
theorem not_isOrder_finsupp_nat_int (d : ℤ) : ¬ Module.IsOrder ℤ (ℕ →₀ ℤ) d := by
  intro h
  have := h.2.1
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℤ) (ι := ℕ))
  exact (not_finite ℕ).elim

/-- A boundary case: `ℕ →₀ ℤ/2` over `ℤ` is torsion (`2` kills it), is not
finitely generated, and has no order. (Its Fitting ideal is `0`: without the finite-generation
clause `0` would be an order of a torsion module, against the printed criterion.)
Catalogue: qt-def-order-of-a-finitely-generated-module. -/
theorem isTorsion_finsupp_nat_zmod_two_and_not_isOrder :
    Module.IsTorsion ℤ (ℕ →₀ ZMod 2) ∧ ¬ Module.Finite ℤ (ℕ →₀ ZMod 2) ∧
      Module.fittingIdeal ℤ (ℕ →₀ ZMod 2) = ⊥ ∧ ∀ d : ℤ, ¬ Module.IsOrder ℤ (ℕ →₀ ZMod 2) d := by
  have hnf : ¬ Module.Finite ℤ (ℕ →₀ ZMod 2) := fun h1 => by
    have h2 : Module.Finite (ZMod 2) (ℕ →₀ ZMod 2) :=
      Module.Finite.of_restrictScalars_finite ℤ (ZMod 2) (ℕ →₀ ZMod 2)
    have := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ZMod 2) (ι := ℕ))
    exact (not_finite ℕ).elim
  refine ⟨fun x => ?_, hnf, ModuleOrderSanity.fittingIdeal_eq_bot_of_not_finite hnf,
    fun d h => hnf h.2.1⟩
  refine ⟨⟨2, mem_nonZeroDivisors_of_ne_zero two_ne_zero⟩, ?_⟩
  ext i
  change (2 : ℤ) • x i = 0
  generalize x i = y
  revert y
  decide

/-- The domain clause: over `ℤ/6`, which is not a domain, the cyclic module `(ℤ/6)/(2)` has
Fitting ideal `(2)` and is not torsion (the non-zero-divisors of `ℤ/6` are its units), and it has
no order. Without the clause `2 ≠ 0` would be an order of it, against the printed criterion.
Catalogue: qt-def-order-of-a-finitely-generated-module. -/
theorem not_isOrder_zmod_six_quotient_two :
    Module.fittingIdeal (ZMod 6) (ZMod 6 ⧸ Ideal.span {(2 : ZMod 6)}) = Ideal.span {2} ∧
      ¬ Module.IsTorsion (ZMod 6) (ZMod 6 ⧸ Ideal.span {(2 : ZMod 6)}) ∧
      ∀ d : ZMod 6, ¬ Module.IsOrder (ZMod 6) (ZMod 6 ⧸ Ideal.span {(2 : ZMod 6)}) d := by
  refine ⟨ModuleOrderSanity.fittingIdeal_quotient _, fun hT => ?_, fun d h => ?_⟩
  · obtain ⟨⟨a, ha⟩, hax⟩ := @hT (Submodule.Quotient.mk 1)
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submonoid.smul_def,
      smul_eq_mul, mul_one, Ideal.mem_span_singleton'] at hax
    obtain ⟨c, hc⟩ := hax
    change c * 2 = a at hc
    subst hc
    have h3 : (3 : ZMod 6) * (c * 2) = 0 := by
      generalize c = c'
      revert c'
      decide
    exact absurd ((mem_nonZeroDivisors_iff.1 ha).2 3 h3) (by decide)
  · have := h.1
    have h23 : (2 : ZMod 6) * 3 = 0 := by decide
    rcases mul_eq_zero.1 h23 with h0 | h0 <;> exact absurd h0 (by decide)

end Rows

section Link

open Matrix

/-- For a map `p` out of `R^s` whose kernel is the image of a matrix `P`, the ideal that the
determinants of relations generate is the ideal of the maximal minors of `P`. -/
theorem ModuleOrderSanity.fittingIdealOf_eq_span_minors {R : Type u} {M : Type v} [CommRing R]
    [AddCommGroup M] [Module R M] {s r : ℕ} (P : Matrix (Fin s) (Fin r) R)
    (p : (Fin s → R) →ₗ[R] M) (hker : LinearMap.ker p = LinearMap.range P.mulVecLin) :
    Module.fittingIdealOf p =
      Ideal.span {d | ∃ c : Fin s ↪ Fin r, d = (P.submatrix id c).det} := by
  rw [Module.span_minors_eq_of_ker_eq_range P p hker]
  apply le_antisymm <;> refine Ideal.span_le.2 ?_
  · rintro _ ⟨v, hv, rfl⟩
    exact Ideal.subset_span ⟨Matrix.of v, id, fun k => LinearMap.mem_ker.2 (hv k), by simp⟩
  · rintro _ ⟨B, h, hB, rfl⟩
    by_cases hh : Function.Injective h
    · let σ : Equiv.Perm (Fin s) := Equiv.ofBijective h (Finite.injective_iff_bijective.1 hh)
      rw [show B.submatrix id h = B.submatrix id σ from rfl, Matrix.det_permute' σ B]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨B, fun i => LinearMap.mem_ker.1 (hB i), rfl⟩)
    · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 hh
      rw [Matrix.det_zero_of_column_eq hne fun k => by simp [hij]]
      exact zero_mem _

/-- The Fitting ideal of a module is the ideal of the maximal minors of any one of its
presentation matrices. -/
theorem ModuleOrderSanity.fittingIdeal_eq_span_minors {R : Type u} {M : Type v} [CommRing R]
    [AddCommGroup M] [Module R M] {s r : ℕ} {P : Matrix (Fin s) (Fin r) R}
    (hP : Module.IsPresentationMatrix R M P) :
    Module.fittingIdeal R M =
      Ideal.span {d | ∃ c : Fin s ↪ Fin r, d = (P.submatrix id c).det} := by
  obtain ⟨p, hp, hker⟩ := hP
  apply le_antisymm
  · refine iSup_le fun n => iSup_le fun π => iSup_le fun hπ => ?_
    have hfp : Module.FinitePresentation R M :=
      Module.IsPresentationMatrix.finitePresentation ⟨p, hp, hker⟩
    obtain ⟨r', g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1
      (Module.FinitePresentation.fg_ker π hπ)
    have hr : LinearMap.ker π = LinearMap.range (Matrix.of fun i j => g j i).mulVecLin := by
      rw [Matrix.range_mulVecLin, ← hg]
      rfl
    rw [ModuleOrderSanity.fittingIdealOf_eq_span_minors _ π hr]
    exact (Module.IsPresentationMatrix.span_minors_eq (R := R) (M := M) ⟨π, hπ, hr⟩
      ⟨p, hp, hker⟩).le
  · rw [← ModuleOrderSanity.fittingIdealOf_eq_span_minors P p hker]
    exact ModuleOrderSanity.fittingIdealOf_le p hp

/-- The two forms of an order agree: for a finitely presented module over a domain, a generator
of the smallest principal ideal containing the Fitting ideal is the same as a greatest common
divisor of the maximal minors of the presentation matrices. -/
theorem Module.isOrder_iff_isOrderB {R : Type u} {M : Type v} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.FinitePresentation R M] (d : R) :
    Module.IsOrder R M d ↔ Module.IsOrderB R M d := by
  obtain ⟨s, r, P, hP⟩ := Module.exists_isPresentationMatrix_iff.2 ‹_›
  have key : ∀ x : R, Module.fittingIdeal R M ≤ Ideal.span {x} ↔
      ∀ c : Fin s ↪ Fin r, x ∣ (P.submatrix id c).det := fun x => by
    rw [ModuleOrderSanity.fittingIdeal_eq_span_minors hP, Ideal.span_le]
    exact ⟨fun h c => Ideal.mem_span_singleton.1 (h ⟨c, rfl⟩),
      fun h y ⟨c, hc⟩ => Ideal.mem_span_singleton.2 (hc ▸ h c)⟩
  rw [Module.isOrder_iff_of_isPresentationMatrix P hP d]
  constructor
  · rintro ⟨-, -, ⟨-, hd⟩, hmin⟩
    exact ⟨(key d).1 hd, fun e he =>
      Ideal.span_singleton_le_span_singleton.1 (hmin ⟨⟨⟨e, rfl⟩⟩, (key e).2 he⟩)⟩
  · rintro ⟨hd, hmax⟩
    refine ⟨inferInstance, inferInstance, ⟨⟨⟨d, rfl⟩⟩, (key d).2 hd⟩, ?_⟩
    rintro J ⟨hJ, hle⟩
    obtain ⟨⟨e, rfl⟩⟩ := hJ
    exact Ideal.span_singleton_le_span_singleton.2 (hmax e ((key e).1 hle))

end Link
