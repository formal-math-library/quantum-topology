import Canon.Skein.Cluster.FockGoncharov.PositiveSpace
import Canon.Skein.Cluster.FockGoncharov.PositiveSpace.Sanity
import Mathlib.RingTheory.HahnSeries.Summable


noncomputable section

open CategoryTheory AlgebraicGeometry PositiveSpaceSanity

namespace QT.Witnesses.Skein.Cluster.FockGoncharov.PositiveSpace

instance isFractionRing_latticeTorus (Λ : Type) [AddCommGroup Λ] [Module.Free ℤ Λ] :
    IsFractionRing (AddMonoidAlgebra ℚ Λ) (torusScheme ℚ Λ).functionField :=
  functionField_isFractionRing_of_affine (.of (AddMonoidAlgebra ℚ Λ))

section Monomial

variable {Λ₁ Λ₂ : Type} [AddCommGroup Λ₁] [AddCommGroup Λ₂] [Module.Free ℤ Λ₁]
  [Module.Free ℤ Λ₂]

def monomialPullback (e : Λ₂ ≃+ Λ₁) :
    (torusScheme ℚ Λ₂).functionField ≃+* (torusScheme ℚ Λ₁).functionField :=
  IsFractionRing.ringEquivOfRingEquiv (A := AddMonoidAlgebra ℚ Λ₂) (B := AddMonoidAlgebra ℚ Λ₁)
    (AddMonoidAlgebra.domCongr ℚ ℚ e).toRingEquiv

theorem monomialPullback_algebraMap (e : Λ₂ ≃+ Λ₁) (a : AddMonoidAlgebra ℚ Λ₂) :
    monomialPullback e (algebraMap _ _ a) =
      algebraMap _ _ (AddMonoidAlgebra.domCongr ℚ ℚ e a) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ a

omit [Module.Free ℤ Λ₁] [Module.Free ℤ Λ₂] in
theorem coeff_domCongr_nonneg (e : Λ₂ ≃+ Λ₁) (a : AddMonoidAlgebra ℚ Λ₂)
    (ha : ∀ v, 0 ≤ a.coeff v) (v : Λ₁) : 0 ≤ (AddMonoidAlgebra.domCongr ℚ ℚ e a).coeff v := by
  obtain ⟨w, rfl⟩ := e.surjective v
  simpa [AddMonoidAlgebra.domCongr] using ha w

theorem mapsTo_monomialPullback (e : Λ₂ ≃+ Λ₁) :
    Set.MapsTo (monomialPullback e) (latticeTorus.positiveRationalFunctions Λ₂)
      (latticeTorus.positiveRationalFunctions Λ₁) := by
  rintro f ⟨a, b, ha, hb, ha', hb', h⟩
  refine ⟨_, _, (AddMonoidAlgebra.domCongr ℚ ℚ e).injective.ne ha |>.trans_eq (map_zero _),
    (AddMonoidAlgebra.domCongr ℚ ℚ e).injective.ne hb |>.trans_eq (map_zero _),
    coeff_domCongr_nonneg e a ha', coeff_domCongr_nonneg e b hb', ?_⟩
  rw [← monomialPullback_algebraMap, ← monomialPullback_algebraMap, ← map_mul, h]

end Monomial

def monomialIso {H₁ H₂ : PositiveTorus} (e : H₂.Λ ≃+ H₁.Λ) : PositiveBirationalIso H₁ H₂ where
  pullback := monomialPullback e
  mapsTo_pullback := mapsTo_monomialPullback e
  mapsTo_pullback_symm := by
    rw [monomialPullback, IsFractionRing.ringEquivOfRingEquiv_symm]
    exact mapsTo_monomialPullback e.symm

def gmInversion : PositiveBirationalIso gm gm :=
  monomialIso (AddEquiv.neg ℤ)

theorem gmInversion_comp_self : (gmInversion ≫ gmInversion : gmB ⟶ gmB) = 𝟙 gmB := by
  refine PositiveBirationalIso.ext ?_
  change (monomialPullback (AddEquiv.neg ℤ)).trans (monomialPullback (AddEquiv.neg ℤ)) =
    RingEquiv.refl _
  have h : (AddMonoidAlgebra.domCongr ℚ ℚ (AddEquiv.neg ℤ)).toRingEquiv.trans
      (AddMonoidAlgebra.domCongr ℚ ℚ (AddEquiv.neg ℤ)).toRingEquiv = RingEquiv.refl _ := by
    ext x : 1
    exact (AddMonoidAlgebra.domCongr ℚ ℚ (AddEquiv.neg ℤ)).symm_apply_apply x
  rw [monomialPullback, ← IsFractionRing.ringEquivOfRingEquiv_comp, h,
    IsFractionRing.ringEquivOfRingEquiv_refl]

def gmInversionMap : PositiveMap gm gm :=
  PositiveTorus.Birational.toPos.map (X := gmB) (Y := gmB) gmInversion

theorem gmInversionMap_character_one :
    gmInversionMap.pullback (gm.character (1 : ℤ)) = gm.character (-1 : ℤ) := by
  apply Subtype.ext
  change monomialPullback (AddEquiv.neg ℤ)
    (algebraMap (AddMonoidAlgebra ℚ ℤ) _ (AddMonoidAlgebra.single 1 1)) =
      algebraMap (AddMonoidAlgebra ℚ ℤ) _ (AddMonoidAlgebra.single (-1) 1)
  rw [monomialPullback_algebraMap, AddMonoidAlgebra.domCongr_single]
  rfl

theorem gmInversionMap_ne_id : gmInversionMap ≠ (𝟙 gm : gm ⟶ gm) := by
  intro h
  have e : (gm.character (-1 : ℤ)).1 = (gm.character (1 : ℤ)).1 := by
    rw [← gmInversionMap_character_one, h]
    rfl
  have e' : algebraMap (AddMonoidAlgebra ℚ ℤ) (torusScheme ℚ ℤ).functionField
      (AddMonoidAlgebra.single (-1) 1) =
        algebraMap (AddMonoidAlgebra ℚ ℤ) _ (AddMonoidAlgebra.single 1 1) := e
  have := (AddMonoidAlgebra.single_left_inj (R := ℚ) one_ne_zero).1
    (IsFractionRing.injective (AddMonoidAlgebra ℚ ℤ) _ e')
  omega

def clusterXTransition : (a b : Bool) → (gmB ⟶ gmB)
  | true, true => 𝟙 gmB
  | false, false => 𝟙 gmB
  | _, _ => gmInversion

def clusterXRankOne : AlgebraicGeometry.PositiveSpace.{0} where
  G := Chaotic Bool
  ψ :=
    { obj := fun _ => gmB
      map := fun {a b} _ => clusterXTransition a b
      map_id := by rintro (_ | _) <;> rfl
      map_comp := by
        rintro (_ | _) (_ | _) (_ | _) _ _ <;>
          simp [clusterXTransition, gmInversion_comp_self] }


def epsilonPow : Multiplicative ℤ →* HahnSeries ℤ ℝ where
  toFun n := HahnSeries.single n.toAdd 1
  map_one' := rfl
  map_mul' m n := by simp [HahnSeries.single_mul_single]

def laurentEmbedding : AddMonoidAlgebra ℚ ℤ →+* HahnSeries ℤ ℝ :=
  (AddMonoidAlgebra.lift ℚ (HahnSeries ℤ ℝ) ℤ epsilonPow).toRingHom

theorem coeff_laurentEmbedding (a : AddMonoidAlgebra ℚ ℤ) (m : ℤ) :
    (laurentEmbedding a).coeff m = (a.coeff m : ℝ) := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single n q =>
    change (AddMonoidAlgebra.lift ℚ (HahnSeries ℤ ℝ) ℤ epsilonPow
      (AddMonoidAlgebra.single n q)).coeff m = _
    rw [AddMonoidAlgebra.lift_single, HahnSeries.coeff_smul]
    change q • (HahnSeries.single n (1 : ℝ)).coeff m = _
    rw [HahnSeries.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : m = n
    · rw [if_pos h, if_pos h.symm, Rat.smul_def, mul_one]
    · rw [if_neg h, if_neg (Ne.symm h), smul_zero, Rat.cast_zero]

theorem laurentEmbedding_injective : Function.Injective laurentEmbedding := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  ext m
  simpa using congrArg (fun F => F.coeff m) ha |>.symm.trans (coeff_laurentEmbedding a m) |>.symm

def epsilonEmbedding : (torusScheme ℚ ℤ).functionField →+* HahnSeries ℤ ℝ :=
  IsFractionRing.lift (A := AddMonoidAlgebra ℚ ℤ) (K := (torusScheme ℚ ℤ).functionField)
    (L := HahnSeries ℤ ℝ) laurentEmbedding_injective

theorem leadingCoeff_laurentEmbedding_pos {a : AddMonoidAlgebra ℚ ℤ} (ha : a ≠ 0)
    (ha' : ∀ v, 0 ≤ a.coeff v) : 0 < (laurentEmbedding a).leadingCoeff := by
  have hne : laurentEmbedding a ≠ 0 := (map_ne_zero_iff _ laurentEmbedding_injective).2 ha
  have h0 := HahnSeries.leadingCoeff_ne_zero.2 hne
  rw [HahnSeries.leadingCoeff_eq, coeff_laurentEmbedding] at h0 ⊢
  exact lt_of_le_of_ne (by exact_mod_cast ha' _) (Ne.symm h0)

theorem leadingCoeff_epsilonEmbedding_pos {f : (torusScheme ℚ ℤ).functionField}
    (hf : f ∈ latticeTorus.positiveRationalFunctions ℤ) :
    0 < (epsilonEmbedding f).leadingCoeff := by
  obtain ⟨a, b, ha, hb, ha', hb', h⟩ := hf
  have e := congrArg epsilonEmbedding h
  rw [map_mul, epsilonEmbedding, IsFractionRing.lift_algebraMap,
    IsFractionRing.lift_algebraMap] at e
  have := congrArg HahnSeries.leadingCoeff e
  rw [HahnSeries.leadingCoeff_mul] at this
  have hb0 := leadingCoeff_laurentEmbedding_pos hb hb'
  have ha0 := leadingCoeff_laurentEmbedding_pos ha ha'
  rw [← this] at ha0
  exact (pos_iff_pos_of_mul_pos ha0).2 hb0

theorem coeff_nonneg_of_le_order {F : HahnSeries ℤ ℝ} (hF : 0 < F.leadingCoeff) {m : ℤ}
    (hm : m ≤ F.order) : 0 ≤ F.coeff m := by
  rcases hm.lt_or_eq with h | rfl
  · rw [HahnSeries.coeff_eq_zero_of_lt_order h]
  · rw [← HahnSeries.leadingCoeff_eq]
    exact hF.le

theorem order_add_of_leadingCoeff_pos {F G : HahnSeries ℤ ℝ} (hF : 0 < F.leadingCoeff)
    (hG : 0 < G.leadingCoeff) : (F + G).order = min F.order G.order := by
  have hpos : 0 < (F + G).coeff (min F.order G.order) := by
    rw [HahnSeries.coeff_add]
    rcases le_total F.order G.order with h | h
    · rw [min_eq_left h]
      refine add_pos_of_pos_of_nonneg ?_ (coeff_nonneg_of_le_order hG h)
      rwa [← HahnSeries.leadingCoeff_eq]
    · rw [min_eq_right h]
      refine add_pos_of_nonneg_of_pos (coeff_nonneg_of_le_order hF h) ?_
      rwa [← HahnSeries.leadingCoeff_eq]
  exact le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hpos.ne')
    (HahnSeries.min_order_le_order_add (HahnSeries.ne_zero_of_coeff_ne_zero hpos.ne'))

abbrev gmLattice : PositiveTorus := { Λ := ℤ }

theorem epsilonEmbedding_ne_zero (f : gmLattice.positiveFunctions) : epsilonEmbedding f.1 ≠ 0 :=
  HahnSeries.leadingCoeff_ne_zero.1 (leadingCoeff_epsilonEmbedding_pos f.2).ne'

def epsilonPointAux : gmLattice.Point (Tropical ℤᵒᵈ) where
  toFun f := Tropical.trop (OrderDual.toDual (-(epsilonEmbedding f.1).order))
  map_add' f g h e := by
    rw [e, map_add, order_add_of_leadingCoeff_pos (leadingCoeff_epsilonEmbedding_pos f.2)
      (leadingCoeff_epsilonEmbedding_pos g.2), ← Tropical.trop_min, ← max_neg_neg, toDual_max]
  map_mul' f g h e := by
    rw [e, map_mul, HahnSeries.order_mul (epsilonEmbedding_ne_zero f)
      (epsilonEmbedding_ne_zero g), ← Tropical.trop_add, neg_add]
    rfl

def epsilonPoint : gm.Point (Tropical ℤᵒᵈ) :=
  epsilonPointAux

theorem laurentEmbedding_single (n : ℤ) :
    laurentEmbedding (AddMonoidAlgebra.single n 1) = HahnSeries.single n 1 := by
  change AddMonoidAlgebra.lift ℚ (HahnSeries ℤ ℝ) ℤ epsilonPow (AddMonoidAlgebra.single n 1) = _
  rw [AddMonoidAlgebra.lift_single, one_smul]
  rfl

theorem epsilonPointAux_character_one :
    epsilonPointAux.toFun (gmLattice.character (1 : ℤ)) =
      Tropical.trop (OrderDual.toDual (-1)) := by
  change Tropical.trop (OrderDual.toDual (-(epsilonEmbedding
    (algebraMap (AddMonoidAlgebra ℚ ℤ) _ (AddMonoidAlgebra.single 1 1))).order)) = _
  rw [epsilonEmbedding, IsFractionRing.lift_algebraMap, laurentEmbedding_single,
    HahnSeries.order_single one_ne_zero]

theorem epsilonPoint_character_one :
    epsilonPoint.toFun (gm.character (1 : ℤ)) = Tropical.trop (OrderDual.toDual (-1)) :=
  epsilonPointAux_character_one

end QT.Witnesses.Skein.Cluster.FockGoncharov.PositiveSpace
