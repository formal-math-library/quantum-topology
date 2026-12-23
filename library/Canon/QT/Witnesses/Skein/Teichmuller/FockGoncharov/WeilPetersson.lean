import Canon.Skein.Teichmuller.FockGoncharov.WeilPetersson
import Canon.Skein.Teichmuller.FockGoncharov.WeilPetersson.Sanity
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

noncomputable section

open AlgebraicGeometry CategoryTheory Order TensorProduct Additive AddCommGroup WeilPeterssonSanity

namespace QT.Witnesses.Skein.Teichmuller.FockGoncharov.WeilPetersson

/-- `x, y ∈ ℚ(x, y)`. -/
abbrev gen (j : Fin 2) : K := algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X j)

theorem algebraMap_ne_zero {p : MvPolynomial (Fin 2) ℚ} (hp : MvPolynomial.eval 0 p ≠ 0) :
    algebraMap (MvPolynomial (Fin 2) ℚ) K p ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ K)).2 fun h => hp (by rw [h, map_zero])

theorem gen_ne_zero (j : Fin 2) : gen j ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ K)).2 (MvPolynomial.X_ne_zero j)

theorem one_add_gen_ne_zero (j : Fin 2) : 1 + gen j ≠ 0 := by
  have := algebraMap_ne_zero (p := 1 + MvPolynomial.X j) (by simp)
  simpa using this

theorem one_add_gen_add_gen_ne_zero : 1 + gen 0 + gen 1 ≠ 0 := by
  have := algebraMap_ne_zero (p := 1 + MvPolynomial.X 0 + MvPolynomial.X 1) (by simp)
  simpa using this

/-- `x, y` are algebraically independent in `ℚ(x, y)`. -/
theorem algebraicIndependent_gen : AlgebraicIndependent ℚ gen :=
  (MvPolynomial.algebraicIndependent_X (Fin 2) ℚ).map'
    (f := IsScalarTower.toAlgHom ℚ (MvPolynomial (Fin 2) ℚ) K) (IsFractionRing.injective _ K)

/-- The Lyness images `y, (1 + y)/x`. -/
abbrev lynessImage : Fin 2 → K := ![gen 1, (1 + gen 1) / gen 0]

/-- `{j : Fin 2 // j ≠ 1} = {0}`. -/
instance uniqueNeOne : Unique {j : Fin 2 // j ≠ 1} where
  default := ⟨0, by decide⟩
  uniq := fun ⟨j, hj⟩ => Subtype.ext (by fin_cases j; rfl; exact (hj rfl).elim)

theorem algebraicIndependent_lynessImage : AlgebraicIndependent ℚ lynessImage := by
  have himg : ∀ f : Fin 2 → K, f '' {(0 : Fin 2)}ᶜ = {f 1} ∧ f '' {(1 : Fin 2)}ᶜ = {f 0} := by
    intro f
    constructor <;> ext z <;> simp [Fin.exists_fin_two, eq_comm]
  have h0 := (AlgebraicIndependent.iff_transcendental_adjoin_image (i := 0)).1
    algebraicIndependent_gen
  rw [(himg gen).1] at h0
  rw [AlgebraicIndependent.iff_transcendental_adjoin_image (i := 1), (himg _).2]
  refine ⟨?_, ?_⟩
  · rw [algebraicIndependent_unique_type_iff]
    show Transcendental ℚ (gen 1)
    exact algebraicIndependent_gen.transcendental 1
  · intro halg
    apply h0.2
    set A := Algebra.adjoin ℚ {gen 1}
    have h1 : IsAlgebraic A ((1 + gen 1) / gen 0 * gen 0) := by
      rw [div_mul_cancel₀ _ (gen_ne_zero 0)]
      exact isAlgebraic_algebraMap (⟨1 + gen 1, A.add_mem A.one_mem
        (Algebra.subset_adjoin rfl)⟩ : A)
    exact halg.of_mul (mem_nonZeroDivisors_of_ne_zero
      (div_ne_zero (one_add_gen_ne_zero 1) (gen_ne_zero 0))) h1

theorem lynessImage_injective :
    Function.Injective (MvPolynomial.aeval (R := ℚ) lynessImage).toRingHom :=
  algebraicIndependent_lynessImage

/-- The Lyness map `(x, y) ↦ (y, (1 + y)/x)` on `ℚ(x, y)`: the mutation of the `A₂` seed
followed by the swap of its two vertices. -/
def lynessHom : K →+* K :=
  IsFractionRing.lift (A := MvPolynomial (Fin 2) ℚ) (K := K) lynessImage_injective

theorem lynessHom_gen (j : Fin 2) : lynessHom (gen j) = lynessImage j := by
  exact (IsFractionRing.lift_algebraMap lynessImage_injective _).trans
    (MvPolynomial.aeval_X _ _)

theorem lynessHom_gen0 : lynessHom (gen 0) = gen 1 := lynessHom_gen 0

theorem lynessHom_gen1 : lynessHom (gen 1) = (1 + gen 1) / gen 0 := lynessHom_gen 1

/-- The Lyness map has order five: the five seeds of `A₂` form a pentagon. -/
theorem lynessHom_five (a : K) :
    lynessHom (lynessHom (lynessHom (lynessHom (lynessHom a)))) = a := by
  have hx := gen_ne_zero 0
  have hy := gen_ne_zero 1
  have h1y := one_add_gen_ne_zero 1
  have h1x := one_add_gen_ne_zero 0
  have h1xy := one_add_gen_add_gen_ne_zero
  have hz : lynessHom ((1 + gen 1) / gen 0) = (1 + gen 0 + gen 1) / (gen 0 * gen 1) := by
    rw [map_div₀, map_add, map_one, lynessHom_gen0, lynessHom_gen1]
    field_simp
    try ring
  have hw : lynessHom ((1 + gen 0 + gen 1) / (gen 0 * gen 1)) = (1 + gen 0) / gen 1 := by
    rw [map_div₀, map_add, map_add, map_one, map_mul, lynessHom_gen0, lynessHom_gen1]
    field_simp
    try ring
  have hv : lynessHom ((1 + gen 0) / gen 1) = gen 0 := by
    rw [map_div₀, map_add, map_one, lynessHom_gen0, lynessHom_gen1]
    field_simp
    try ring
  have key : (lynessHom.comp (lynessHom.comp (lynessHom.comp (lynessHom.comp lynessHom)))) =
      RingHom.id K := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin 2) ℚ)) ?_
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
    · simp only [RingHom.comp_apply, ← MvPolynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply, eq_ratCast, map_ratCast]
    · fin_cases j
      · show lynessHom (lynessHom (lynessHom (lynessHom (lynessHom (gen 0))))) = gen 0
        rw [lynessHom_gen0, lynessHom_gen1, hz, hw, hv]
      · show lynessHom (lynessHom (lynessHom (lynessHom (lynessHom (gen 1))))) = gen 1
        rw [lynessHom_gen1, hz, hw, hv, lynessHom_gen0]
  exact congrArg (fun f : K →+* K => f a) key

/-- The Lyness automorphism of `ℚ(x, y)`. -/
def lyness : K ≃+* K :=
  RingEquiv.ofRingHom lynessHom (lynessHom.comp (lynessHom.comp (lynessHom.comp lynessHom)))
    (RingHom.ext lynessHom_five) (RingHom.ext lynessHom_five)

theorem lyness_apply (a : K) : lyness a = lynessHom a := rfl

/-- The automorphism `Spec e` of `P = Spec ℚ(x, y)` (so that `(Spec e)^* = e` on `ℚ(x, y)`). -/
def specIso (e : K ≃+* K) : P ≅ P where
  hom := Spec.map (CommRingCat.ofHom e.toRingHom)
  inv := Spec.map (CommRingCat.ofHom e.symm.toRingHom)
  hom_inv_id := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    convert Spec.map_id (CommRingCat.of K)
    ext a
    exact e.apply_symm_apply a
  inv_hom_id := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    convert Spec.map_id (CommRingCat.of K)
    ext a
    exact e.symm_apply_apply a

/-- `Spec e` as an element of `Aut P`. -/
def specAut (e : K ≃+* K) : Aut P := specIso e

/-- `(Spec e)^* = e` on `ℚ(x, y) ⊆ Q(P)`. -/
theorem functionFieldPullback_specIso (e : K ≃+* K) (a : K) :
    (specIso e).hom.functionFieldPullback.hom (algebraMap K P.functionField a) =
      algebraMap K P.functionField (e a) := by
  unfold Scheme.Hom.functionFieldPullback
  rw [RingHom.algebraMap_toAlgebra]
  erw [← CommRingCat.comp_apply]
  erw [StructureSheaf.toStalk_stalkSpecializes_assoc]
  erw [stalkMap_toStalk]
  · rfl
  · exact specializes_of_eq (genericPoint_eq_of_isOpenImmersion _)

/-- A commutative group acting on `ℚ(x, y)` acts on `P` by `γ ↦ Spec (φ γ)`. -/
def specAction {Γ : Type*} [CommGroup Γ] (φ : Γ →* RingAut K) : Γ →* Aut P where
  toFun γ := specAut (φ γ)
  map_one' := by
    refine Iso.ext ?_
    show Spec.map (CommRingCat.ofHom (φ 1).toRingHom) = 𝟙 P
    rw [map_one]
    exact Spec.map_id (CommRingCat.of K)
  map_mul' γ δ := by
    refine Iso.ext ?_
    rw [Aut.Aut_mul_def]
    show Spec.map (CommRingCat.ofHom (φ (γ * δ)).toRingHom) =
      Spec.map (CommRingCat.ofHom (φ δ).toRingHom) ≫ Spec.map (CommRingCat.ofHom (φ γ).toRingHom)
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, mul_comm, map_mul]
    rfl

theorem functionFieldPullback_specAction {Γ : Type*} [CommGroup Γ] (φ : Γ →* RingAut K) (γ : Γ)
    (a : K) : (haveI := Iso.isIso_hom (specAction φ γ)
      (specAction φ γ).hom.functionFieldPullback.hom) (algebraMap K P.functionField a) =
      algebraMap K P.functionField (φ γ a) :=
  functionFieldPullback_specIso (φ γ) a

theorem lyness_pow_five : lyness ^ 5 = 1 :=
  RingEquiv.ext fun a => lynessHom_five a

/-- `ℤ/5` acting on `ℚ(x, y)` through the Lyness automorphism (the cluster modular group of the
pentagon, FG's `Γ_S` for the disc with five marked points). -/
def lynessZMod : Multiplicative (ZMod 5) →* RingAut K where
  toFun γ := lyness ^ (Multiplicative.toAdd γ).val
  map_one' := by simp
  map_mul' γ δ := by
    rw [toAdd_mul, ZMod.val_add, ← pow_add]
    conv_rhs => rw [← Nat.mod_add_div (_ + _) 5]
    rw [pow_add, pow_mul, lyness_pow_five, one_pow, mul_one]

/-- `ℤ` acting on `ℚ(x, y)` by `n ↦ lyness^{-n}` (so that `γ` pushes seeds forward). -/
def lynessInt : Multiplicative ℤ →* RingAut K := zpowersHom (RingAut K) lyness⁻¹

section Step

variable {F : Type*} [Field F]

theorem symbol_steinberg (x : Fˣ) (h : (1 : F) - x ≠ 0) :
    MilnorK2.symbol (ofMul (Units.mk0 (1 - (x : F)) h)) (ofMul x) = 0 := by
  show QuotientAddGroup.mk _ = 0
  rw [QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.subset_closure ⟨x, h, rfl⟩

theorem weilPeterssonK2_feed2 (A : Fin 2 → Fˣ) : feed2.weilPeterssonK2 A =
    MilnorK2.symbol (ofMul (A 0)) (ofMul (A 1)) - MilnorK2.symbol (ofMul (A 1)) (ofMul (A 0)) := by
  simp only [ClusterAlgebra.Feed.weilPeterssonK2, Fin.sum_univ_two,
    ClusterAlgebra.Feed.twoFormCoeff, feed2, Pi.one_apply, one_mul, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, zero_smul, zero_add, add_zero, neg_smul, one_smul, sub_eq_add_neg]

theorem weilPeterssonWedge_feed2 (A : Fin 2 → Fˣ) : feed2.weilPeterssonWedge A =
    ExteriorSquare.wedge (ofMul (A 0)) (ofMul (A 1)) -
      ExteriorSquare.wedge (ofMul (A 1)) (ofMul (A 0)) := by
  simp only [ClusterAlgebra.Feed.weilPeterssonWedge, Fin.sum_univ_two,
    ClusterAlgebra.Feed.twoFormCoeff, feed2, Pi.one_apply, one_mul, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, zero_smul, zero_add, add_zero, neg_smul, one_smul, sub_eq_add_neg]

theorem ofMul_neg (b : Fˣ) : ofMul (-b) = ofMul (-1 : Fˣ) + ofMul b := by
  rw [← ofMul_mul, neg_one_mul]

theorem ofMul_neg_one_two : ofMul (-1 : Fˣ) + ofMul (-1) = 0 := by
  rw [← ofMul_mul]; simp only [mul_neg, mul_one, neg_neg, ofMul_one]

/-- The seed `(a', b') = (b, (1 + b)/a)` obtained from `(a, b)` by the Lyness step. -/
theorem ofMul_lyness {a b b' : Fˣ} (hc : (1 : F) + b ≠ 0) (h1 : (b' : F) = (1 + b) / a) :
    ofMul b' = ofMul (Units.mk0 _ hc) - ofMul a := by
  rw [← ofMul_div]
  exact congrArg ofMul (Units.ext (by rw [h1, Units.val_div_eq_div_val, Units.val_mk0]))

/-- FG (1.29) in `K₂ ⊗ ℚ`: the class `∑ ε̃_ab {A_a, A_b}` does not change under the step. -/
theorem k2_step (A A' : Fin 2 → Fˣ) (hc : (1 : F) + A 1 ≠ 0) (h0 : A' 0 = A 1)
    (h1 : (A' 1 : F) = (1 + A 1) / A 0) :
    (1 : ℚ) ⊗ₜ[ℤ] feed2.weilPeterssonK2 A' = (1 : ℚ) ⊗ₜ[ℤ] feed2.weilPeterssonK2 A := by
  set c := Units.mk0 _ hc
  set m := ofMul (-1 : Fˣ)
  have s1 : MilnorK2.symbol (ofMul c) m + MilnorK2.symbol (ofMul c) (ofMul (A 1)) = 0 := by
    rw [← map_add, ← ofMul_neg]
    have : c = Units.mk0 (1 - ((-A 1 : Fˣ) : F)) (by simpa using hc) :=
      Units.ext (by simp [c])
    rw [this]
    exact symbol_steinberg _ _
  have s2 : MilnorK2.symbol m (ofMul c) + MilnorK2.symbol (ofMul (A 1)) (ofMul c) = 0 := by
    rw [← AddMonoidHom.add_apply, ← map_add, ← ofMul_neg]
    have h' : (1 : F) - c ≠ 0 := by simp [c]
    have : -A 1 = Units.mk0 (1 - (c : F)) h' := Units.ext (by simp [c])
    rw [this]
    exact symbol_steinberg _ _
  have hm1 : MilnorK2.symbol (ofMul c) m + MilnorK2.symbol (ofMul c) m = 0 := by
    rw [← map_add, ofMul_neg_one_two, map_zero]
  have hm2 : MilnorK2.symbol m (ofMul c) + MilnorK2.symbol m (ofMul c) = 0 := by
    rw [← AddMonoidHom.add_apply, ← map_add, ofMul_neg_one_two, map_zero, AddMonoidHom.zero_apply]
  have hD : (2 : ℤ) • (MilnorK2.symbol (ofMul (A 1)) (ofMul c) -
      MilnorK2.symbol (ofMul c) (ofMul (A 1))) = 0 := by
    rw [two_zsmul]
    have e : ∀ X Y Smc Scm : MilnorK2 F, (X - Y) + (X - Y) = (Smc + X) + (Smc + X) - (Scm + Y) -
        (Scm + Y) - (Smc + Smc) + (Scm + Scm) := fun _ _ _ _ => by abel
    rw [e _ _ (MilnorK2.symbol m (ofMul c)) (MilnorK2.symbol (ofMul c) m), s2, s1, hm2, hm1]
    simp
  rw [weilPeterssonK2_feed2, weilPeterssonK2_feed2, h0, ofMul_lyness hc h1]
  simp only [map_sub, AddMonoidHom.sub_apply]
  rw [← sub_eq_zero, ← tmul_sub]
  have : MilnorK2.symbol (ofMul (A 1)) (ofMul c) - MilnorK2.symbol (ofMul (A 1)) (ofMul (A 0)) -
      (MilnorK2.symbol (ofMul c) (ofMul (A 1)) - MilnorK2.symbol (ofMul (A 0)) (ofMul (A 1))) -
      (MilnorK2.symbol (ofMul (A 0)) (ofMul (A 1)) - MilnorK2.symbol (ofMul (A 1)) (ofMul (A 0)))
      = MilnorK2.symbol (ofMul (A 1)) (ofMul c) - MilnorK2.symbol (ofMul c) (ofMul (A 1)) := by
    abel
  rw [this, show (1 : ℚ) = (2 : ℤ) • (1 / 2 : ℚ) by norm_num, TensorProduct.smul_tmul, hD,
    tmul_zero]

theorem wedge_add_wedge (x y : Additive Fˣ) :
    ExteriorSquare.wedge x y + ExteriorSquare.wedge y x = 0 := by
  show QuotientAddGroup.mk' _ (x ⊗ₜ y) + QuotientAddGroup.mk' _ (y ⊗ₜ x) = 0
  rw [← map_add, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.subset_closure ⟨x, y, rfl⟩

theorem delta_symbol (x : F) :
    BlochGroup.delta (BlochGroup.symbol x) = BlochGroup.preDelta (BlochGroup.freeSymbol x) ⊗ₜ 1 :=
  rfl

theorem preDelta_freeSymbol (x : F) (h0 : x ≠ 0) (h1 : 1 - x ≠ 0) :
    BlochGroup.preDelta (BlochGroup.freeSymbol x) =
      ExteriorSquare.wedge (ofMul (Units.mk0 (1 - x) h1)) (ofMul (Units.mk0 x h0)) := by
  have hx1 : x ≠ 1 := fun e => h1 (by rw [e, sub_self])
  rw [BlochGroup.freeSymbol, dif_pos ⟨h0, hx1⟩, BlochGroup.preDelta,
    Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_zsmul,
    dif_pos (by exact ⟨h0, h1⟩)]
  rfl

/-- FG §14 in `Λ² ⊗ ℚ`: under the step, `W` changes by `δ` of `-2 {-b}₂`. -/
theorem wedge_step (A A' : Fin 2 → Fˣ) (hc : (1 : F) + A 1 ≠ 0) (h0 : A' 0 = A 1)
    (h1 : (A' 1 : F) = (1 + A 1) / A 0) :
    (1 : ℚ) ⊗ₜ[ℤ] feed2.weilPeterssonWedge A' - (1 : ℚ) ⊗ₜ[ℤ] feed2.weilPeterssonWedge A =
      (-2 : ℚ) • TensorProduct.comm ℤ _ ℚ (BlochGroup.delta (BlochGroup.symbol (-(A 1 : F)))) := by
  set c := Units.mk0 _ hc
  set m := ofMul (-1 : Fˣ)
  have hw : ∀ h h', ExteriorSquare.wedge (ofMul (Units.mk0 (1 - -(A 1 : F)) h))
      (ofMul (Units.mk0 (-(A 1 : F)) h')) =
      ExteriorSquare.wedge (ofMul c) m + ExteriorSquare.wedge (ofMul c) (ofMul (A 1)) := by
    intro h h'
    rw [← map_add, ← ofMul_neg]
    congr 2 <;> exact Units.ext (by simp [c])
  have e2 : ExteriorSquare.wedge (ofMul c) m + ExteriorSquare.wedge (ofMul c) m = 0 := by
    rw [← map_add, ofMul_neg_one_two, map_zero]
  rw [delta_symbol, preDelta_freeSymbol _ (neg_ne_zero.2 (A 1).ne_zero)
    (by rwa [sub_neg_eq_add]), hw, comm_tmul, TensorProduct.smul_tmul',
    show (-2 : ℚ) • (1 : ℚ) = ((-2 : ℤ) • (1 : ℚ)) by norm_num, TensorProduct.smul_tmul,
    weilPeterssonWedge_feed2, weilPeterssonWedge_feed2, h0, ofMul_lyness hc h1]
  simp only [map_sub, AddMonoidHom.sub_apply]
  rw [← tmul_sub]
  congr 1
  rw [eq_neg_of_add_eq_zero_left (wedge_add_wedge (ofMul (A 1)) (ofMul c))]
  have : (-2 : ℤ) • (ExteriorSquare.wedge (ofMul c) m +
      ExteriorSquare.wedge (ofMul c) (ofMul (A 1))) =
      -(ExteriorSquare.wedge (ofMul c) m + ExteriorSquare.wedge (ofMul c) m) +
        (-2 : ℤ) • ExteriorSquare.wedge (ofMul c) (ofMul (A 1)) := by abel
  rw [this, e2]
  abel

/-- `σ_* {x}₂ = {σ x}₂`. -/
theorem blochGroup_map_symbol {F' : Type*} [Field F'] (σ : F →+* F') (x : F) :
    BlochGroup.map σ (BlochGroup.symbol x) = BlochGroup.symbol (σ x) := by
  show QuotientAddGroup.mk _ = QuotientAddGroup.mk _
  congr 1
  by_cases hy : x ≠ 0 ∧ x ≠ 1
  · rw [BlochGroup.freeSymbol, dif_pos hy, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply,
      one_zsmul]
    rfl
  · have h' : ¬(σ x ≠ 0 ∧ σ x ≠ 1) := fun h => hy
      ⟨fun e => h.1 (by rw [e, map_zero]), fun e => h.2 (by rw [e, map_one])⟩
    rw [BlochGroup.freeSymbol, dif_neg hy, map_zero, BlochGroup.freeSymbol, dif_neg h']

theorem milnorK2_map_feed2 (σ : F →+* F) (A : Fin 2 → Fˣ) :
    MilnorK2.map σ (feed2.weilPeterssonK2 A) =
      feed2.weilPeterssonK2 (fun j => Units.map (σ : F →* F) (A j)) := by
  rw [weilPeterssonK2_feed2, weilPeterssonK2_feed2, map_sub]
  rfl

theorem exteriorSquare_map_feed2 (σ : F →+* F) (A : Fin 2 → Fˣ) :
    ExteriorSquare.map (Units.map (σ : F →* F)).toAdditive (feed2.weilPeterssonWedge A) =
      feed2.weilPeterssonWedge (fun j => Units.map (σ : F →* F) (A j)) := by
  rw [weilPeterssonWedge_feed2, weilPeterssonWedge_feed2, map_sub]
  rfl

end Step

/-- The cluster coordinates `(xₙ, xₙ₊₁) = lynessⁿ (x, y)` of the `n`-th seed,
`xₙ₋₁xₙ₊₁ = 1 + xₙ`. -/
def lcoord (n : ℤ) (j : Fin 2) : P.functionFieldˣ :=
  Units.mk0 (algebraMap K P.functionField ((lyness ^ n) (gen j)))
    ((map_ne_zero _).2 ((map_ne_zero _).2 (gen_ne_zero j)))

theorem lcoord_val (n : ℤ) (j : Fin 2) :
    (lcoord n j : P.functionField) = algebraMap K P.functionField ((lyness ^ n) (gen j)) := rfl

theorem lcoord_succ0 (n : ℤ) : lcoord (n + 1) 0 = lcoord n 1 := Units.ext <| by
  rw [lcoord_val, lcoord_val, zpow_add_one, RingAut.mul_apply, lyness_apply,
    lynessHom_gen0]

theorem lcoord_succ1 (n : ℤ) :
    (lcoord (n + 1) 1 : P.functionField) = (1 + lcoord n 1) / lcoord n 0 := by
  rw [lcoord_val, lcoord_val, lcoord_val, zpow_add_one, RingAut.mul_apply, lyness_apply,
    lynessHom_gen1, map_div₀, map_add, map_one, map_div₀, map_add, map_one]

theorem one_add_lcoord (n : ℤ) : (1 : P.functionField) + lcoord n 1 ≠ 0 := by
  have := (map_ne_zero (algebraMap K P.functionField)).2
    ((map_ne_zero (lyness ^ n)).2 (one_add_gen_ne_zero 1))
  rwa [map_add, map_one, map_add, map_one] at this

/-- The class `∑ ε̃ {A_a, A_b}` in `K₂ ⊗ ℚ` is the same in all seeds. -/
theorem k2_lcoord (n : ℤ) : (1 : ℚ) ⊗ₜ[ℤ] feed2.weilPeterssonK2 (lcoord n) =
    (1 : ℚ) ⊗ₜ[ℤ] feed2.weilPeterssonK2 (lcoord 0) := by
  induction n using Int.induction_on with
  | zero => rfl
  | succ k ih =>
    exact (k2_step _ _ (one_add_lcoord k) (lcoord_succ0 k) (lcoord_succ1 k)).trans ih
  | pred k ih =>
    have h := k2_step _ _ (one_add_lcoord (-(k : ℤ) - 1)) (lcoord_succ0 _) (lcoord_succ1 _)
    rw [sub_add_cancel] at h
    exact h.symm.trans ih

theorem pull_lcoord {Γ : Type*} [CommGroup Γ] (φ : Γ →* RingAut K) (γ : Γ) (n : ℤ) (j : Fin 2) :
    ((Units.map ((haveI := Iso.isIso_hom (specAction φ γ)
      (specAction φ γ).hom.functionFieldPullback.hom) : P.functionField →* P.functionField)
      (lcoord n j) : P.functionFieldˣ) : P.functionField) =
      algebraMap K P.functionField (φ γ ((lyness ^ n) (gen j))) :=
  functionFieldPullback_specAction φ γ _

theorem pull_lcoord_zmod (γ : Multiplicative (ZMod 5)) (n : ℤ) (j : Fin 2) :
    Units.map ((haveI := Iso.isIso_hom (specAction lynessZMod γ)
      (specAction lynessZMod γ).hom.functionFieldPullback.hom) :
      P.functionField →* P.functionField) (lcoord n j) =
      lcoord ((Multiplicative.toAdd γ).val + n) j := Units.ext <| by
  rw [pull_lcoord, lcoord_val, zpow_add, RingAut.mul_apply, zpow_natCast]
  rfl

theorem pull_lcoord_int (γ : Multiplicative ℤ) (n : ℤ) (j : Fin 2) :
    Units.map ((haveI := Iso.isIso_hom (specAction lynessInt γ⁻¹)
      (specAction lynessInt γ⁻¹).hom.functionFieldPullback.hom) :
      P.functionField →* P.functionField) (lcoord n j) =
      lcoord (Multiplicative.toAdd γ + n) j := Units.ext <| by
  rw [pull_lcoord, lcoord_val, zpow_add, RingAut.mul_apply, lynessInt, zpowersHom_apply, toAdd_inv,
    inv_zpow', neg_neg]

/-- `W₀ = {x, y} - {y, x} ∈ K₂(Q(P))` lies in `H²(P, ℤ_M(2))` (no codimension-one points). -/
def classZero : P.weightTwoMotivicH2 hP :=
  ⟨feed2.weilPeterssonK2 (lcoord 0), AddMonoidHom.mem_ker.2 (funext fun y => isEmptyElim y)⟩

theorem toK2_tmul {X : Scheme.{0}} [IsIntegral X]
    {hX : ∀ z : X, coheight z = 1 → IsDiscreteValuationRing (X.presheaf.stalk z)}
    (w : X.weightTwoMotivicH2 hX) :
    Scheme.weightTwoMotivicH2Rat.toK2 X hX ((1 : ℚ) ⊗ₜ[ℤ] w) =
      (1 : ℚ) ⊗ₜ[ℤ] (w : MilnorK2 X.functionField) := by
  rw [Scheme.weightTwoMotivicH2Rat.toK2, LinearMap.baseChange_tmul,
    AddMonoidHom.coe_toIntLinearMap, AddSubgroup.coe_subtype]

theorem toK2_classZero : Scheme.weightTwoMotivicH2Rat.toK2 P hP ((1 : ℚ) ⊗ₜ[ℤ] classZero) =
    (1 : ℚ) ⊗ₜ[ℤ] feed2.weilPeterssonK2 (lcoord 0) :=
  toK2_tmul classZero

theorem pentagon_invariant (γ : Multiplicative (ZMod 5)) :
    (1 : ℚ) ⊗ₜ[ℤ] MilnorK2.map (haveI := Iso.isIso_hom (specAction lynessZMod γ)
      (specAction lynessZMod γ).hom.functionFieldPullback.hom)
      (feed2.weilPeterssonK2 (lcoord 0)) = (1 : ℚ) ⊗ₜ[ℤ] feed2.weilPeterssonK2 (lcoord 0) := by
  rw [milnorK2_map_feed2, funext fun j => pull_lcoord_zmod γ 0 j]
  exact k2_lcoord _

theorem pentagon_mem_invariants : (1 : ℚ) ⊗ₜ[ℤ] classZero ∈
    Scheme.weightTwoMotivicH2Rat.invariants P hP (specAction lynessZMod) := by
  simp only [Scheme.weightTwoMotivicH2Rat.invariants, Submodule.mem_iInf,
    LinearMap.mem_eqLocus, LinearMap.comp_apply]
  intro γ
  rw [toK2_classZero, LinearMap.baseChange_tmul, AddMonoidHom.coe_toIntLinearMap]
  exact pentagon_invariant γ

theorem pentagon_toK2_eq (t : Multiplicative (ZMod 5)) :
    Scheme.weightTwoMotivicH2Rat.toK2 P hP ((1 : ℚ) ⊗ₜ[ℤ] classZero) =
      (1 : ℚ) ⊗ₜ[ℤ] feed2.weilPeterssonK2 (lcoord ((Multiplicative.toAdd t).val : ℤ)) := by
  rw [toK2_classZero]
  exact (k2_lcoord _).symm

/-- The Weil–Petersson class of the pentagon (FG §14, (1.29)). `X = Spec ℚ(x, y)`, the generic
point of the `A₂` cluster variety `A_{SL₂, Ŝ}` of the disc `S` with five marked points; the seeds
(triangulations of the pentagon) `t ∈ ℤ/5` with coordinates `(xₜ, xₜ₊₁)`, `xₜ₋₁xₜ₊₁ = 1 + xₜ`,
exchange matrix `[[0, 1], [-1, 0]]`; `Γ_S = ℤ/5` acting by the Lyness (cluster modular)
automorphism `(x, y) ↦ (y, (1 + y)/x)`; `W = 1 ⊗ ({x, y} - {y, x})`. -/
def weilPeterssonClassPentagon : P.WeilPeterssonClass hP (specAction lynessZMod)
    (fun _ : Multiplicative (ZMod 5) => feed2)
    (fun t => lcoord ((Multiplicative.toAdd t).val : ℤ)) where
  toClass := (1 : ℚ) ⊗ₜ[ℤ] classZero
  mem_invariants := pentagon_mem_invariants
  toK2_eq := pentagon_toK2_eq

/-- Partial sums over `ℤ`: `zsum β (n + 1) = zsum β n + β n`, `zsum β 0 = 0`. -/
def zsum {M : Type*} [AddCommGroup M] (β : ℤ → M) : ℤ → M
  | (n : ℕ) => ∑ k ∈ Finset.range n, β k
  | Int.negSucc n => -∑ k ∈ Finset.range (n + 1), β (-((k + 1 : ℕ) : ℤ))

theorem zsum_succ {M : Type*} [AddCommGroup M] (β : ℤ → M) (n : ℤ) :
    zsum β (n + 1) = zsum β n + β n := by
  rcases n with n | n
  · show zsum β ((n + 1 : ℕ) : ℤ) = zsum β (n : ℕ) + β n
    simp only [zsum, Finset.sum_range_succ]
  · rcases n with _ | n
    · show zsum β ((0 : ℕ) : ℤ) = -∑ k ∈ Finset.range 1, β (-((k + 1 : ℕ) : ℤ)) + β (-1)
      simp [zsum]
    · show zsum β (Int.negSucc n) = zsum β (Int.negSucc (n + 1)) + β (-((n + 2 : ℕ) : ℤ))
      simp only [zsum, Finset.sum_range_succ]
      abel

theorem zsum_pred {M : Type*} [AddCommGroup M] (β : ℤ → M) (n : ℤ) :
    zsum β (n - 1) = zsum β n - β (n - 1) := by
  rw [eq_sub_iff_add_eq, ← zsum_succ, sub_add_cancel]

theorem zsum_shift_gen {M : Type*} [AddCommGroup M] (β : ℤ → M) (L : M →+ M) (m : ℤ)
    (hL : ∀ k, L (β k) = β (m + k)) (k : ℤ) : zsum β (m + k) - zsum β m = L (zsum β k) := by
  induction k using Int.induction_on with
  | zero => rw [add_zero, sub_self]; exact (map_zero _).symm
  | succ k ih => rw [← add_assoc, zsum_succ, zsum_succ, map_add, ← ih, hL]; abel
  | pred k ih =>
    rw [← add_sub_assoc, zsum_pred, zsum_pred, map_sub, ← ih, hL, add_sub_assoc]
    abel

section Seq

variable {F : Type*} [Field F] (c : ℤ → Fin 2 → Fˣ)

/-- `b_k = -2 ⊗ {-xₖ₊₁}₂`, the transition across the `k`-th mutation. -/
def blochSeq (k : ℤ) : ℚ ⊗[ℤ] BlochGroup F := (-2 : ℚ) ⊗ₜ[ℤ] BlochGroup.symbol (-(c k 1 : F))

/-- `δ ⊗ ℚ` on `ℚ ⊗ B₂(F)`. -/
abbrev deltaRat : ℚ ⊗[ℤ] BlochGroup F →ₗ[ℚ] ℚ ⊗[ℤ] ExteriorSquare (Additive Fˣ) :=
  LinearMap.liftBaseChange ℚ
    ((TensorProduct.comm ℤ _ ℚ).toLinearMap ∘ₗ (BlochGroup.delta (F := F)).toIntLinearMap)

variable {c} (h1 : ∀ n, (1 : F) + c n 1 ≠ 0) (h0 : ∀ n, c (n + 1) 0 = c n 1)
  (hs : ∀ n, (c (n + 1) 1 : F) = (1 + c n 1) / c n 0)
include h1 h0 hs

theorem deltaRat_blochSeq (k : ℤ) : deltaRat (blochSeq c k) =
    (1 : ℚ) ⊗ₜ[ℤ] feed2.weilPeterssonWedge (c (k + 1)) -
      (1 : ℚ) ⊗ₜ[ℤ] feed2.weilPeterssonWedge (c k) := by
  rw [deltaRat, blochSeq, LinearMap.liftBaseChange_tmul]
  exact (wedge_step _ _ (h1 k) (h0 k) (hs k)).symm

theorem deltaRat_zsum (n : ℤ) : deltaRat (zsum (blochSeq c) n) =
    (1 : ℚ) ⊗ₜ[ℤ] feed2.weilPeterssonWedge (c n) -
      (1 : ℚ) ⊗ₜ[ℤ] feed2.weilPeterssonWedge (c 0) := by
  induction n using Int.induction_on with
  | zero => rw [sub_self]; exact map_zero _
  | succ k ih => rw [zsum_succ, map_add, ih, deltaRat_blochSeq h1 h0 hs]; abel
  | pred k ih =>
    rw [zsum_pred, map_sub, ih, deltaRat_blochSeq h1 h0 hs, sub_add_cancel]
    abel

theorem deltaRat_zsum_sub (s t : ℤ) :
    deltaRat (zsum (blochSeq c) t - zsum (blochSeq c) s) =
      (1 : ℚ) ⊗ₜ[ℤ] feed2.weilPeterssonWedge (c t) -
        (1 : ℚ) ⊗ₜ[ℤ] feed2.weilPeterssonWedge (c s) := by
  rw [map_sub, deltaRat_zsum h1 h0 hs, deltaRat_zsum h1 h0 hs]
  abel

end Seq

/-- `b_k` for the pentagon. -/
abbrev bloch (k : ℤ) : ℚ ⊗[ℤ] BlochGroup P.functionField := blochSeq lcoord k

/-- `γ` acting on `ℚ ⊗ B₂(Q(P))` by `(ρ γ⁻¹)^*`. -/
abbrev blochAct (γ : Multiplicative ℤ) :
    ℚ ⊗[ℤ] BlochGroup P.functionField →ₗ[ℚ] ℚ ⊗[ℤ] BlochGroup P.functionField :=
  (AddMonoidHom.toIntLinearMap
    (BlochGroup.map (haveI := Iso.isIso_hom (specAction lynessInt γ⁻¹)
      (specAction lynessInt γ⁻¹).hom.functionFieldPullback.hom))).baseChange ℚ

theorem blochAct_bloch (γ : Multiplicative ℤ) (k : ℤ) :
    blochAct γ (bloch k) = bloch (Multiplicative.toAdd γ + k) := by
  rw [blochAct, bloch, bloch, blochSeq, blochSeq, LinearMap.baseChange_tmul,
    AddMonoidHom.coe_toIntLinearMap,
    blochGroup_map_symbol, map_neg, ← congrArg Units.val (pull_lcoord_int γ k 1), Units.coe_map]
  rfl

theorem zsum_shift (γ : Multiplicative ℤ) (k : ℤ) :
    zsum bloch (Multiplicative.toAdd γ + k) - zsum bloch (Multiplicative.toAdd γ) =
      blochAct γ (zsum bloch k) :=
  zsum_shift_gen bloch (blochAct γ).toAddMonoidHom _ (blochAct_bloch γ) k

theorem avatar_d₂_lift (t : Multiplicative ℤ) :
    trivialComplex.d₂ ((1 : ℚ) ⊗ₜ[ℤ] feed2.weilPeterssonWedge (lcoord (Multiplicative.toAdd t))) =
      0 := by
  rw [Scheme.WeightTwoMotivicComplex.d₂, LinearMap.baseChange_tmul,
    AddMonoidHom.coe_toIntLinearMap, show trivialComplex.res _ = 0 from DFinsupp.ext isEmptyElim,
    tmul_zero]

theorem avatar_d₁_transition (s t : Multiplicative ℤ) :
    Scheme.WeightTwoMotivicComplex.d₁ (X := P)
      (zsum bloch (Multiplicative.toAdd t) - zsum bloch (Multiplicative.toAdd s)) =
    (1 : ℚ) ⊗ₜ[ℤ] feed2.weilPeterssonWedge (lcoord (Multiplicative.toAdd t)) -
      (1 : ℚ) ⊗ₜ[ℤ] feed2.weilPeterssonWedge (lcoord (Multiplicative.toAdd s)) :=
  deltaRat_zsum_sub one_add_lcoord lcoord_succ0 lcoord_succ1 _ _

theorem avatar_map_lift (γ t : Multiplicative ℤ) :
    (1 : ℚ) ⊗ₜ[ℤ] feed2.weilPeterssonWedge (lcoord (Multiplicative.toAdd (γ • t))) =
      (1 : ℚ) ⊗ₜ[ℤ] ExteriorSquare.map (Units.map
        ((haveI := Iso.isIso_hom (specAction lynessInt γ⁻¹)
          (specAction lynessInt γ⁻¹).hom.functionFieldPullback.hom) :
          P.functionField →* P.functionField)).toAdditive
        (feed2.weilPeterssonWedge (lcoord (Multiplicative.toAdd t))) := by
  rw [exteriorSquare_map_feed2, funext fun j => pull_lcoord_int γ _ j, smul_eq_mul, toAdd_mul]

theorem avatar_map_transition (γ s t : Multiplicative ℤ) :
    zsum bloch (Multiplicative.toAdd (γ • t)) - zsum bloch (Multiplicative.toAdd (γ • s)) =
      blochAct γ (zsum bloch (Multiplicative.toAdd t) - zsum bloch (Multiplicative.toAdd s)) := by
  rw [map_sub, ← zsum_shift, ← zsum_shift, smul_eq_mul, smul_eq_mul, toAdd_mul, toAdd_mul]
  abel

/-- The motivic avatar of the pentagon (FG §14). `X = Spec ℚ(x, y)` (generic point of the `A₂`
cluster variety), the seeds of the pentagon indexed by `ℤ` (seed `n` has coordinates
`(xₙ, xₙ₊₁)`, `xₙ₋₁xₙ₊₁ = 1 + xₙ`, period five), `Γ = ℤ` acting by powers of the Lyness
automorphism and by translation on seeds; `W_n = (xₙ ∧ xₙ₊₁ - xₙ₊₁ ∧ xₙ) ⊗ 1`, transitions
`b_{s,t} = ∑_{s ≤ k < t} -2 ⊗ {-xₖ₊₁}₂` (the dilogarithm symbols of the mutations). -/
def weilPeterssonAvatarPentagon : P.WeilPeterssonAvatar hP (specAction lynessInt)
    (fun _ : Multiplicative ℤ => feed2) (fun t => lcoord (Multiplicative.toAdd t))
    trivialComplex where
  transition s t := zsum bloch (Multiplicative.toAdd t) - zsum bloch (Multiplicative.toAdd s)
  d₂_lift := avatar_d₂_lift
  d₁_transition := avatar_d₁_transition
  transition_trans _ _ _ := (sub_add_sub_cancel' _ _ _).symm
  map_lift := avatar_map_lift
  map_transition := avatar_map_transition

end QT.Witnesses.Skein.Teichmuller.FockGoncharov.WeilPetersson
