import Canon.RepresentationTheory.GeometricLanglands.Whittaker.NondegenerateCharacter
import Mathlib.Algebra.DualNumber
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.RingTheory.Bialgebra.SymmetricAlgebra

noncomputable section

open CategoryTheory MonoidalCategory Opposite HopfAlgebra AlgebraicGeometry
open scoped TensorProduct DualNumber

universe u

/-- The coordinate ring `Sym(ℚ) = ℚ[y]` of `𝔾_a`. -/
abbrev GaRing : Type := SymmetricAlgebra ℚ ℚ

/-- The root homomorphism `𝔾_a → 𝔾_a`, `y ↦ X`. -/
def uGa : GaRing →ₐ[ℚ] Polynomial ℚ :=
  SymmetricAlgebra.lift ((LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight Polynomial.X)

/-- A map `𝔾_a → 𝔾_a` that is not a group homomorphism, `y ↦ X²`. -/
def sqGa : GaRing →ₐ[ℚ] Polynomial ℚ :=
  SymmetricAlgebra.lift ((LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight (Polynomial.X ^ 2))

/-- A linear coordinate `y ↦ f(y) X` on `Sym(V)` is a group homomorphism `𝔾_a → Spec Sym(V)`. -/
theorem rootHom_add_lift {V : Type} [AddCommGroup V] [Module ℚ V] (f : V →ₗ[ℚ] ℚ) :
    WithConv.toConv ((Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.X 1 :
      MvPolynomial (Fin 2) ℚ)).comp (SymmetricAlgebra.lift (f.smulRight Polynomial.X))) =
    WithConv.toConv ((Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ)).comp
      (SymmetricAlgebra.lift (f.smulRight Polynomial.X))) *
      WithConv.toConv ((Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ)).comp
        (SymmetricAlgebra.lift (f.smulRight Polynomial.X))) := by
  apply WithConv.ofConv_injective
  apply SymmetricAlgebra.algHom_ext
  refine LinearMap.ext fun v => ?_
  show _ = (WithConv.toConv ((Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ)).comp
      (SymmetricAlgebra.lift (f.smulRight Polynomial.X))) *
      WithConv.toConv ((Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ)).comp
        (SymmetricAlgebra.lift (f.smulRight Polynomial.X)))) (SymmetricAlgebra.ι ℚ V v)
  rw [AlgHom.convMul_apply, SymmetricAlgebra.comul_ι]
  simp only [Fin.isValue, LinearMap.coe_comp, LinearMap.coe_coe, AlgHom.coe_comp,
    Function.comp_apply, SymmetricAlgebra.lift_ι_apply, LinearMap.coe_smulRight, map_smul,
    Polynomial.aeval_X, smul_add, map_add, Algebra.TensorProduct.lift_tmul, map_one, mul_one,
    Algebra.mul_smul_comm, one_mul]

/-- Test (`SL₂`): the coordinate `y` of `N⁻ = 𝔾_a` is a non-degenerate character.
Catalogue: rt-def-non-degenerate-character-unipotent-radical. -/
theorem isNondegenerateCharacter_y :
    IsNondegenerateCharacter (fun _ : Unit => uGa) (SymmetricAlgebra.ι ℚ ℚ 1) := by
  refine ⟨fun _ => rootHom_add_lift _, SymmetricAlgebra.comul_ι ℚ ℚ 1, fun _ => ?_⟩
  rw [uGa, SymmetricAlgebra.lift_ι_apply, LinearMap.smulRight_apply, LinearMap.id_apply,
    one_smul]
  exact Polynomial.X_ne_zero

/-- Non-instance: in rank `≥ 2` a single simple-root coordinate is degenerate.
Catalogue: rt-def-non-degenerate-character-unipotent-radical. -/
theorem not_isNondegenerateCharacter_coord {k H I : Type*} [CommRing k] [CommRing H]
    [Bialgebra k H] {u : I → (H →ₐ[k] Polynomial k)} (c : SimpleRootCoordinates u) {i j : I}
    (h : i ≠ j) : ¬ IsNondegenerateCharacter u (c.coord i) :=
  fun hc => hc.2.2 j (c.rootHom_coord_of_ne h)

/-- Non-instance: the constant `1` is not primitive (`Δ1 = 1 ⊗ 1`), although `u(1) = 1 ≠ 0`.
Catalogue: rt-def-non-degenerate-character-unipotent-radical. -/
theorem not_isNondegenerateCharacter_one :
    ¬ IsNondegenerateCharacter (fun _ : Unit => uGa) (1 : GaRing) := by
  intro hc
  have h := congrArg (fun z => LinearMap.mul' ℚ ℚ (TensorProduct.map Coalgebra.counit
    Coalgebra.counit z)) hc.2.1
  simp only [Bialgebra.comul_one, Algebra.TensorProduct.one_def, TensorProduct.map_tmul,
    Bialgebra.counit_one, LinearMap.mul'_apply, mul_one, map_add, left_eq_add, one_ne_zero] at h

/-- Non-instance: `u(y) = X²` is not a group homomorphism `𝔾_a → 𝔾_a`, so `y` is not
non-degenerate for it (although `u(y) ≠ 0` and `y` is primitive; its differential is zero).
Catalogue: rt-def-non-degenerate-character-unipotent-radical. -/
theorem not_isNondegenerateCharacter_sqGa :
    ¬ IsNondegenerateCharacter (fun _ : Unit => sqGa) (SymmetricAlgebra.ι ℚ ℚ 1) := by
  intro hc
  have h := congrArg (fun φ : WithConv (GaRing →ₐ[ℚ] MvPolynomial (Fin 2) ℚ) =>
    MvPolynomial.eval (fun _ => (1 : ℚ)) (φ (SymmetricAlgebra.ι ℚ ℚ 1))) (hc.1 ())
  simp only at h
  rw [AlgHom.convMul_apply, SymmetricAlgebra.comul_ι] at h
  simp only [Fin.isValue, sqGa, AlgHom.coe_comp, Function.comp_apply,
    SymmetricAlgebra.lift_ι_apply, LinearMap.coe_smulRight, LinearMap.id_coe, id_eq, one_smul,
    map_pow, Polynomial.aeval_X, map_add, MvPolynomial.eval_X, Algebra.TensorProduct.lift_tmul,
    map_one, mul_one, one_mul, one_pow] at h
  norm_num at h

section Generic

variable {k H : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H] {I : Type*} [Fintype I]
  {u : I → (H →ₐ[k] Polynomial k)} (c : SimpleRootCoordinates u) {M : Type*} [Monoid M]
  (ψ : AddChar k M)

/-- Test (`SL₂`, and every simple root): `Ψ(u_{α_j}(x)) = ψ(Res x)`.
Catalogue: rt-def-generic-character-unipotent-radical. -/
theorem whittakerCharacter_rootPoint (j : I) (x : LaurentSeries k) :
    c.whittakerCharacter ψ (rootPoint (u j) x) = ψ (x.coeff (-1)) := by
  have h : u j (∑ i, c.coord i) = Polynomial.X := by
    rw [map_sum, Finset.sum_eq_single j (fun i _ hij => c.rootHom_coord_of_ne hij)
      (fun hj => absurd (Finset.mem_univ j) hj), c.rootHom_coord_self]
  show ψ ((((Polynomial.aeval x).comp (u j)).comp (AlgHom.id k H) (∑ i, c.coord i)).coeff (-1)) = _
  rw [AlgHom.comp_id, AlgHom.comp_apply, h, Polynomial.aeval_X]

/-- Degenerate (a torus, no simple roots): `Ψ` is trivial.
Catalogue: rt-def-generic-character-unipotent-radical. -/
theorem whittakerCharacter_of_isEmpty [IsEmpty I] : c.whittakerCharacter ψ = 1 := by
  ext g
  show ψ ((g.val.ofConv (∑ i, c.coord i)).coeff (-1)) = 1
  simp only [Finset.univ_eq_empty, Finset.sum_empty, map_zero, Int.reduceNeg,
    HahnSeries.coeff_zero, AddChar.map_zero_eq_one]

end Generic

section Lie

variable {ι K L : Type*} [Fintype ι] [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} (b : LieAlgebra.Basis ι H)

omit [CharZero K] [FiniteDimensional K L] in
lemma e_mem_lieSpan (i : ι) : b.e i ∈ LieSubalgebra.lieSpan K L (Set.range b.e) :=
  LieSubalgebra.subset_lieSpan (Set.mem_range_self i)

omit [FiniteDimensional K L] in
lemma killingForm_f_e_of_ne {i j : ι} (hij : i ≠ j) : killingForm K L (b.f j) (b.e i) = 0 := by
  have key : killingForm K L ⁅b.h j, b.f j⁆ (b.e i) = 0 := by
    rw [LieModule.traceForm_apply_lie_apply, ← lie_skew, b.lie_e_f_ne i j hij, neg_zero,
      map_zero]
  rw [(b.sl2 j).lie_h_f_nsmul] at key
  simpa only [map_neg, LinearMap.map_smul_of_tower, LinearMap.neg_apply, LinearMap.smul_apply,
    nsmul_eq_mul, Nat.cast_ofNat, neg_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] using key

omit [FiniteDimensional K L] in
lemma killingForm_h_e (i j : ι) : killingForm K L (b.h i) (b.e j) = 0 := by
  have key : killingForm K L (b.h i) ⁅b.h j, b.e j⁆ = 0 := by
    rw [← LieModule.traceForm_apply_lie_apply, b.lie_h_h, map_zero, LinearMap.zero_apply]
  rw [(b.sl2 j).lie_h_e_nsmul] at key
  simpa only [LinearMap.map_smul_of_tower, nsmul_eq_mul, Nat.cast_ofNat, mul_eq_zero,
    OfNat.ofNat_ne_zero, false_or] using key

omit [CharZero K] [FiniteDimensional K L] in
lemma pinningNilpotent_apply (x : L) : b.pinningNilpotent x =
    ∑ l, (killingForm K L (b.e l) (b.f l))⁻¹ * killingForm K L (b.f l) x := by
  simp only [LieAlgebra.Basis.pinningNilpotent, LinearMap.coe_sum, LinearMap.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Test (`𝔰𝔩₂`, and every simple root of a pinning with `κ(e_i, f_i) ≠ 0`): `ψ(e_i) = 1`.
Catalogue: rt-def-non-degenerate-character-maximal-unipotent. -/
theorem whittakerCharacter_e (i : ι) (hi : killingForm K L (b.e i) (b.f i) ≠ 0) :
    b.whittakerCharacter ⟨b.e i, e_mem_lieSpan b i⟩ = 1 := by
  change b.pinningNilpotent (b.e i) = 1
  rw [pinningNilpotent_apply, Fintype.sum_eq_single i (fun l hl => by
      rw [killingForm_f_e_of_ne b (Ne.symm hl), mul_zero]),
    LieModule.traceForm_comm K L L (b.f i) (b.e i)]
  exact inv_mul_cancel₀ hi

/-- `ψ` vanishes on `[𝔫, 𝔫]`: `ψ([e_i, e_j]) = 0`.
Catalogue: rt-def-non-degenerate-character-maximal-unipotent. -/
theorem whittakerCharacter_lie_e_e (i j : ι) :
    b.whittakerCharacter ⟨⁅b.e i, b.e j⁆,
      LieSubalgebra.lie_mem _ (e_mem_lieSpan b i) (e_mem_lieSpan b j)⟩ = 0 := by
  change b.pinningNilpotent ⁅b.e i, b.e j⁆ = 0
  rw [pinningNilpotent_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [← LieModule.traceForm_apply_lie_apply, ← lie_skew]
  rcases eq_or_ne i l with rfl | hl
  · rw [(b.sl2 i).lie_e_f, LinearMap.map_neg, LinearMap.neg_apply, killingForm_h_e, neg_zero,
      mul_zero]
  · rw [b.lie_e_f_ne i l hl, neg_zero, map_zero, LinearMap.zero_apply, mul_zero]

/-- Degenerate (rank zero): `ψ = 0`.
Catalogue: rt-def-non-degenerate-character-maximal-unipotent. -/
theorem basis_whittakerCharacter_of_isEmpty [IsEmpty ι] : b.whittakerCharacter = 0 := by
  ext x
  show b.pinningNilpotent x = 0
  simp only [LieAlgebra.Basis.pinningNilpotent, Finset.univ_eq_empty, Finset.sum_empty,
    LinearMap.zero_apply]

omit [CharZero K] [FiniteDimensional K L] in
lemma one_tmul_mem_lieI0 {x : L} (hx : x ∈ LieSubalgebra.lieSpan K L (Set.range b.e)) :
    (1 : PowerSeries K) ⊗ₜ x ∈ (LieSubalgebra.lieSpan K L (Set.range b.e)).toSubmodule.comap
      ((TensorProduct.lid K L).toLinearMap ∘ₗ (PowerSeries.coeff (R := K) 0).rTensor L) := by
  simpa only [Submodule.mem_comap, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearMap.rTensor_tmul, PowerSeries.coeff_one, ↓reduceIte, TensorProduct.lid_tmul, one_smul,
    LieSubalgebra.mem_toSubmodule] using hx

omit [CharZero K] [FiniteDimensional K L] in
lemma X_tmul_mem_lieI0 (x : L) :
    (PowerSeries.X : PowerSeries K) ⊗ₜ x ∈
      (LieSubalgebra.lieSpan K L (Set.range b.e)).toSubmodule.comap
        ((TensorProduct.lid K L).toLinearMap ∘ₗ (PowerSeries.coeff (R := K) 0).rTensor L) := by
  simp only [Submodule.mem_comap, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearMap.rTensor_tmul, PowerSeries.coeff_zero_X, TensorProduct.zero_tmul, map_zero, zero_mem]

/-- Agreement: on constant arcs `1 ⊗ x`, `x ∈ 𝔫`, `ψ_G` (all simple roots) is Raskin's `ψ`.
Catalogue: rt-def-partial-whittaker-character-q-category-d-iwq-partial-whittak. -/
theorem partialWhittakerCharacter_univ_one_tmul [DecidableEq ι]
    (x : LieSubalgebra.lieSpan K L (Set.range b.e)) :
    b.partialWhittakerCharacter Finset.univ ⟨1 ⊗ₜ (x : L), one_tmul_mem_lieI0 b x.2⟩ =
      b.whittakerCharacter x := by
  show (∑ i ∈ Finset.univ, (killingForm K L (b.e i) (b.f i))⁻¹ • killingForm K L (b.f i))
      ((TensorProduct.lid K L) ((PowerSeries.coeff (R := K) 0).rTensor L (1 ⊗ₜ (x : L)))) =
    b.pinningNilpotent x
  rw [LinearMap.rTensor_tmul, PowerSeries.coeff_one, if_pos rfl, TensorProduct.lid_tmul, one_smul,
    LieAlgebra.Basis.pinningNilpotent]

/-- `ψ_Q(1 ⊗ e_i) = 1` for `i ∈ J` and `0` for `i ∉ J` (when `κ(e_i, f_i) ≠ 0`).
Catalogue: rt-def-partial-whittaker-character-q-category-d-iwq-partial-whittak. -/
theorem partialWhittakerCharacter_e [DecidableEq ι] (J : Finset ι) (i : ι)
    (hi : killingForm K L (b.e i) (b.f i) ≠ 0) :
    b.partialWhittakerCharacter J ⟨1 ⊗ₜ b.e i, one_tmul_mem_lieI0 b (e_mem_lieSpan b i)⟩ =
      if i ∈ J then 1 else 0 := by
  show (∑ l ∈ J, (killingForm K L (b.e l) (b.f l))⁻¹ • killingForm K L (b.f l))
      ((TensorProduct.lid K L) ((PowerSeries.coeff (R := K) 0).rTensor L (1 ⊗ₜ b.e i))) = _
  rw [LinearMap.rTensor_tmul, PowerSeries.coeff_one, if_pos rfl, TensorProduct.lid_tmul, one_smul,
    LinearMap.sum_apply]
  split_ifs with hJ
  · rw [Finset.sum_eq_single_of_mem i hJ (fun l _ hl => by
        rw [LinearMap.smul_apply, killingForm_f_e_of_ne b (Ne.symm hl), smul_zero]),
      LinearMap.smul_apply, LieModule.traceForm_comm K L L (b.f i) (b.e i), smul_eq_mul]
    exact inv_mul_cancel₀ hi
  · refine Finset.sum_eq_zero fun l hl => ?_
    rw [LinearMap.smul_apply, killingForm_f_e_of_ne b (fun h : i = l => hJ (h ▸ hl)), smul_zero]

/-- `ψ_Q` vanishes on `t𝔤[[t]]` (the affine root direction): `ψ_Q(t ⊗ x) = 0`.
Catalogue: rt-def-partial-whittaker-character-q-category-d-iwq-partial-whittak. -/
theorem partialWhittakerCharacter_X_tmul [DecidableEq ι] (J : Finset ι) (x : L) :
    b.partialWhittakerCharacter J ⟨PowerSeries.X ⊗ₜ x, X_tmul_mem_lieI0 b x⟩ = 0 := by
  simp only [LieAlgebra.Basis.partialWhittakerCharacter, LinearMap.domRestrict_apply,
    LinearMap.coe_comp, LinearMap.coe_sum, LinearMap.coe_smul, LinearEquiv.coe_coe,
    Function.comp_apply, LinearMap.rTensor_tmul, PowerSeries.coeff_zero_X, TensorProduct.zero_tmul,
    map_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_zero, Finset.sum_const_zero]

/-- Degenerate (`Q = B`, no simple roots in the Levi): `ψ_Q = 0`.
Catalogue: rt-def-partial-whittaker-character-q-category-d-iwq-partial-whittak. -/
theorem partialWhittakerCharacter_empty [DecidableEq ι] : b.partialWhittakerCharacter ∅ = 0 := by
  ext x
  simp only [LieAlgebra.Basis.partialWhittakerCharacter, Finset.sum_empty, LinearMap.zero_comp,
    LinearMap.domRestrict_apply, LinearMap.zero_apply]

end Lie

section Prestack

variable {k : Type u} [CommRing k] {Y : CommAlgCat.{u} k ⥤ Type u} (B : CommAlgCat.{u} k)
  (y : Y.obj B)

/-- Degenerate (no Dynkin vertices): `χ = 0`.
Catalogue: rt-con-whittaker-character-2. -/
theorem whittakerCharacterMap_of_isEmpty {I : Type*} [Fintype I] [IsEmpty I]
    (χ : I → (Y ⟶ forget (CommAlgCat.{u} k))) : ((whittakerCharacterMap χ).app B y : B) = 0 := by
  show (∑ i, ((χ i).app B y : B)) = 0
  rw [Finset.univ_eq_empty, Finset.sum_empty]

/-- Two vertices: `χ = χ₀ + χ₁`.
Catalogue: rt-con-whittaker-character-2. -/
theorem whittakerCharacterMap_two (χ : Fin 2 → (Y ⟶ forget (CommAlgCat.{u} k))) :
    ((whittakerCharacterMap χ).app B y : B) = ((χ 0).app B y : B) + ((χ 1).app B y : B) := by
  show (∑ i, ((χ i).app B y : B)) = _
  rw [Fin.sum_univ_two]

/-- One vertex (`GL₂`): `ev = τ ∘ ev₁`.
Catalogue: rt-con-whittaker-evaluation-map-ev-q-g. -/
theorem whittakerEvaluationMap_unique (V : Unit → Type u) [∀ i, AddCommGroup (V i)]
    [∀ i, Module k (V i)] (ev : ∀ i, Y ⟶ linearVectorGroup k (V i))
    (τ : ∀ i, Module.Dual k (V i)) :
    ((whittakerEvaluationMap V ev τ).app B y : B) =
      DFunLike.coe (F := Module.Dual k (V ()) →ₗ[k] B) ((ev ()).app B y) (τ ()) := by
  show (∑ i, DFunLike.coe (F := Module.Dual k (V i) →ₗ[k] B) ((ev i).app B y) (τ i)) = _
  rw [Fintype.sum_unique]

/-- Degenerate (`GL₁`, `I = Fin 0`): `ev = 0`.
Catalogue: rt-con-whittaker-evaluation-map-ev-q-g. -/
theorem whittakerEvaluationMap_fin_zero (V : Fin 0 → Type u) [∀ i, AddCommGroup (V i)]
    [∀ i, Module k (V i)] (ev : ∀ i, Y ⟶ linearVectorGroup k (V i))
    (τ : ∀ i, Module.Dual k (V i)) : ((whittakerEvaluationMap V ev τ).app B y : B) = 0 := by
  show (∑ i, DFunLike.coe (F := Module.Dual k (V i) →ₗ[k] B) ((ev i).app B y) (τ i)) = 0
  rw [Finset.univ_eq_empty, Finset.sum_empty]

end Prestack

section RightAction

variable {k H : Type*} [CommRing k] [CommRing H] [Bialgebra k H]

/-- `ψ^R(x) = id ⋆ x` (convolution on the right): the right regular action.
Catalogue: rt-con-right-action-anti-homomorphism-r-n-d-1. -/
theorem rightInfinitesimalAction_eq_convMul
    (x : Module.Dual k H) : WithConv.toConv (Coalgebra.rightInfinitesimalAction x) =
      WithConv.toConv (LinearMap.id : H →ₗ[k] H) *
        WithConv.toConv (Algebra.linearMap k H ∘ₗ x) := by
  have key : (TensorProduct.rid k H).toLinearMap ∘ₗ x.lTensor H =
      LinearMap.mul' k H ∘ₗ TensorProduct.map LinearMap.id (Algebra.linearMap k H ∘ₗ x) :=
    TensorProduct.ext' fun a b => by
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Algebra.smul_def, mul_comm,
        TensorProduct.map_tmul, LinearMap.id_coe, id_eq, Algebra.linearMap_apply,
        LinearMap.mul'_apply]
  rw [LinearMap.convMul_def, WithConv.ofConv_toConv, WithConv.ofConv_toConv,
    Coalgebra.rightInfinitesimalAction, ← LinearMap.comp_assoc, key, LinearMap.comp_assoc]

/-- `ψ^R(x)` is a derivation of `k[N₊]` when `x` is a point derivation at the identity
(`x ∈ 𝔫₊`): the vector field of the right action.
Catalogue: rt-con-right-action-anti-homomorphism-r-n-d-1. -/
theorem rightInfinitesimalAction_mul (f : Module.Dual k H)
    (hf : ∀ a b, f (a * b) = Coalgebra.counit a * f b + f a * Coalgebra.counit b) (a b : H) :
    Coalgebra.rightInfinitesimalAction f (a * b) =
      a * Coalgebra.rightInfinitesimalAction f b + Coalgebra.rightInfinitesimalAction f a * b := by
  let Lf : H ⊗[k] H →ₗ[k] H := ↑(TensorProduct.rid k H) ∘ₗ LinearMap.lTensor H f
  let Le : H ⊗[k] H →ₗ[k] H := ↑(TensorProduct.rid k H) ∘ₗ LinearMap.lTensor H Coalgebra.counit
  have key : ∀ P Q : H ⊗[k] H, Lf (P * Q) = Le P * Lf Q + Lf P * Le Q := by
    intro P Q
    induction P using TensorProduct.induction_on with
    | zero => simp only [zero_mul, map_zero, add_zero]
    | add P₁ P₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]; ring
    | tmul a₁ a₂ =>
      induction Q using TensorProduct.induction_on with
      | zero => simp only [mul_zero, map_zero, add_zero]
      | add Q₁ Q₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]; ring
      | tmul b₁ b₂ =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.coe_comp, LinearEquiv.coe_coe,
          Function.comp_apply, LinearMap.lTensor_tmul, hf, TensorProduct.rid_tmul,
          Algebra.smul_def, map_add, map_mul, Lf, Le]
        ring
  have hε : ∀ c : H, Le (Coalgebra.comul c) = c := fun c => by
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul, Le]
  have := key (Coalgebra.comul a) (Coalgebra.comul b)
  rw [hε, hε, ← Bialgebra.comul_mul] at this
  simpa only [Coalgebra.rightInfinitesimalAction, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, Lf] using this

/-- Degenerate (the unit `ε` of `H^∨`, the identity of `N₊` acting): `ψ^R(ε) = id`.
Catalogue: rt-con-right-action-anti-homomorphism-r-n-d-1. -/
theorem rightInfinitesimalAction_counit :
    Coalgebra.rightInfinitesimalAction (Coalgebra.counit : H →ₗ[k] k) = LinearMap.id := by
  ext h
  simp only [Coalgebra.rightInfinitesimalAction, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul,
    LinearMap.id_coe, id_eq]

/-- Test (`𝔾_a = Spec Sym(ℚ)`): `ψ^R(d/dy)(y) = 1` for a functional `x` with `x(1) = 0` and
`x(y) = 1`.
Catalogue: rt-con-right-action-anti-homomorphism-r-n-d-1. -/
theorem rightInfinitesimalAction_dAtZero (x : Module.Dual ℚ GaRing) (h1 : x 1 = 0)
    (hy : x (SymmetricAlgebra.ι ℚ ℚ 1) = 1) :
    Coalgebra.rightInfinitesimalAction x (SymmetricAlgebra.ι ℚ ℚ 1) = 1 := by
  simp only [Coalgebra.rightInfinitesimalAction, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, SymmetricAlgebra.comul_ι, map_add, LinearMap.lTensor_tmul,
    TensorProduct.rid_tmul, h1, hy, zero_smul, one_smul, zero_add]

end RightAction

section ImageSubscheme

lemma ofIdeals_eq_bot {X : Scheme} (I : (U : X.affineOpens) → Ideal Γ(X, U))
    (hI : ∀ U, I U = ⊥) : Scheme.IdealSheafData.ofIdeals I = ⊥ :=
  le_bot_iff.mp ((Scheme.IdealSheafData.ofIdeals_mono fun U => (hI U).le).trans
    (Scheme.IdealSheafData.ofIdeals_ideal ⊥).le)

/-- Degenerate (`Λ = 𝒪_X`): `X₀ ≅ X`, through the closed immersion `X₀ ↪ X`.
Catalogue: rt-def-closed-subscheme-x-0-associated-lambda-0. -/
theorem imageSubscheme_id (X : Scheme) :
    Nonempty (Scheme.imageSubscheme (𝟙 (X.presheaf ⋙ forget₂ CommRingCat RingCat)) ≅ X) := by
  unfold Scheme.imageSubscheme Scheme.imageIdealSheaf
  rw [ofIdeals_eq_bot]
  · exact ⟨asIso (⊥ : X.IdealSheafData).subschemeι⟩
  · intro U
    ext x
    simp only [Functor.comp_obj, CommRingCat.forgetToRingCat_obj, NatTrans.id_app, RingCat.hom_id,
      RingHom.mem_ker, RingHom.id_apply, Submodule.mem_bot]

/-- The zero presheaf of rings on `X`. -/
def zeroRingPresheaf (X : Scheme) : X.Opensᵒᵖ ⥤ RingCat :=
  (Functor.const _).obj (RingCat.of PUnit)

/-- The unique map `𝒪_X → 0`. -/
def toZeroRingPresheaf (X : Scheme) :
    X.presheaf ⋙ forget₂ CommRingCat RingCat ⟶ zeroRingPresheaf X where
  app _ := RingCat.ofHom ⟨⟨⟨fun _ => PUnit.unit, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩
  naturality _ _ _ := rfl

/-- Non-instance (`Λ = 0`): `X₀` is empty.
Catalogue: rt-def-closed-subscheme-x-0-associated-lambda-0. -/
theorem imageSubscheme_zero_isEmpty (X : Scheme) :
    IsEmpty (Scheme.imageSubscheme (toZeroRingPresheaf X)) := by
  unfold Scheme.imageSubscheme
  have h : Scheme.imageIdealSheaf (toZeroRingPresheaf X) = ⊤ :=
    top_le_iff.mp (Scheme.IdealSheafData.le_ofIdeals_iff.mpr fun U x _ =>
      RingHom.mem_ker.mpr rfl)
  rw [h]
  infer_instance

end ImageSubscheme

section Sheaves

variable {C D : Type*} [Category C] [Category D] [HasShift C ℤ] {F : D ⥤ C} {G : C ⥤ D}
  (adj : F ⊣ G)

/-- `exp/𝔾_m` corepresents `M ↦ Hom(j^* M, e[-1])`: it is the `*`-extension.
Catalogue: rt-def-gm-averaged-exponential-sheaf. -/
theorem gmAveragedExp_hom [MonoidalCategory C] (M : D) :
    Nonempty ((M ⟶ adj.gmAveragedExp) ≃ (F.obj M ⟶ (shiftFunctor C (-1 : ℤ)).obj (𝟙_ C))) :=
  ⟨(adj.homEquiv M _).symm⟩

/-- `j^*(exp/𝔾_m) ≅ e[-1]` when `j_*` is fully faithful (`j` an open embedding).
Catalogue: rt-def-gm-averaged-exponential-sheaf. -/
theorem gmAveragedExp_restrict [MonoidalCategory C] [G.Full] [G.Faithful] :
    Nonempty (F.obj adj.gmAveragedExp ≅ (shiftFunctor C (-1 : ℤ)).obj (𝟙_ C)) :=
  ⟨(asIso adj.counit).app _⟩

/-- Agreement (`PGL₂`: `T = 𝔾_m`, `Z_G = 1`, `R_{Z_G} = e`, `r = 1`): `(⊠exp)/T = exp/𝔾_m`.
Catalogue: rt-con-t-twisted-boxed-exponential-sheaf. -/
theorem twistedBoxedExp_fin_one [MonoidalCategory C] :
    adj.twistedBoxedExp (𝟙_ C) (Fin 1) = adj.gmAveragedExp := by
  rw [Adjunction.twistedBoxedExp, Adjunction.gmAveragedExp, Fintype.card_fin, Nat.cast_one]

/-- Degenerate (a torus, `r = 0`): `(⊠exp)/T ≅ j_* R_{Z_G}`, unshifted.
Catalogue: rt-con-t-twisted-boxed-exponential-sheaf. -/
theorem twistedBoxedExp_of_isEmpty (R : C) (I : Type*) [Fintype I] [IsEmpty I] :
    Nonempty (adj.twistedBoxedExp R I ≅ G.obj R) := by
  rw [Adjunction.twistedBoxedExp, Fintype.card_eq_zero, Nat.cast_zero, neg_zero]
  exact ⟨G.mapIso ((shiftFunctorZero C ℤ).app R)⟩

end Sheaves

section Model

/-- The coordinate ring `Sym(ℚ²) = ℚ[y₀, y₁]` of `𝔾_a²`, the unipotent radical of `SL₂ × SL₂`. -/
abbrev GaSqRing : Type := SymmetricAlgebra ℚ (Fin 2 → ℚ)

/-- The simple root homomorphisms `u_{α_j} : 𝔾_a → 𝔾_a²`, `t ↦ t e_j`: `y_i ↦ δ_ij X`. -/
def uGaSq (j : Fin 2) : GaSqRing →ₐ[ℚ] Polynomial ℚ :=
  SymmetricAlgebra.lift ((LinearMap.proj j : (Fin 2 → ℚ) →ₗ[ℚ] ℚ).smulRight Polynomial.X)

/-- The simple-root coordinates `y_i = ι(e_i)` of `N = 𝔾_a²` (`G = SL₂ × SL₂`, two simple roots):
each `y_i` is primitive, `u_{α_i}^* y_i = X` and `u_{α_j}^* y_i = 0` for `j ≠ i`.
See more: fgkv-geometric-whittaker, §5.3, unnumbered (p. 20) (the coordinates `u_i : N → 𝔾_a`).
Catalogue: rt-def-generic-character-unipotent-radical. -/
def simpleRootCoordinatesSLTwoSq : SimpleRootCoordinates uGaSq where
  coord i := SymmetricAlgebra.ι ℚ _ (Pi.single i 1)
  rootHom_add j := rootHom_add_lift _
  isAdditiveCharacter i := SymmetricAlgebra.comul_ι ℚ _ _
  rootHom_coord_self i := by
    rw [uGaSq, SymmetricAlgebra.lift_ι_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      Pi.single_eq_same, one_smul]
  rootHom_coord_of_ne {i j} h := by
    rw [uGaSq, SymmetricAlgebra.lift_ι_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      Pi.single_eq_of_ne' h, zero_smul]

/-- On the model: `Σ_i y_i` pulls back to `X` along `u_{α₀}` (`Ψ ∘ u_{α₀} = ψ ∘ Res`). -/
theorem simpleRootCoordinatesSLTwoSq_sum :
    ∑ i, uGaSq 0 (simpleRootCoordinatesSLTwoSq.coord i) = Polynomial.X := by
  rw [Fin.sum_univ_two, simpleRootCoordinatesSLTwoSq.rootHom_coord_self,
    simpleRootCoordinatesSLTwoSq.rootHom_coord_of_ne (by decide), add_zero]

end Model
