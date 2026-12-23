import Canon.Skein.Cluster.FockGoncharov.PositiveSpace
import Canon.Lemmas.AlgebraicGeometry.EquivariantChart
import Mathlib.RingTheory.HahnSeries.Lex
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section

open CategoryTheory AlgebraicGeometry

/-- The Laurent polynomial ring `ℚ[ℤⁿ]`. -/
local notation "𝕃" n:max => AddMonoidAlgebra ℚ (Fin n →₀ ℤ)

/-- The coordinate `x_j`. -/
local notation "𝕩" j:max => AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ)

namespace PositiveSpaceSanity

/-- The chaotic groupoid on `α`: exactly one morphism between any two objects. -/
def Chaotic (α : Type) : Type := α

/-- The groupoid structure of `Chaotic α`. -/
instance (α : Type) : Groupoid (Chaotic α) where
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  inv _ := ()
  inv_comp _ := rfl
  comp_inv _ := rfl

/-- An element of `α` as an object of `Chaotic α`. -/
def Chaotic.of {α : Type} (a : α) : Chaotic α := a

/-- The unique morphism `a ⟶ b` of `Chaotic α`. -/
def Chaotic.hom {α : Type} (a b : Chaotic α) : a ⟶ b := ()

/-- A chaotic groupoid on a non-empty type is connected. -/
instance (α : Type) [Nonempty α] : IsConnected (Chaotic α) :=
  IsConnected.of_induct (j₀ := Chaotic.of (Classical.arbitrary α)) fun _ h0 h j =>
    (h (Chaotic.hom _ j)).1 h0

/-- The multiplicative group `𝔾_m`, the torus of the lattice `ℤ`. -/
def gm : PositiveTorus := { Λ := ℤ }

/-- `𝔾_m` as an object of the groupoid of positive birational isomorphisms. -/
abbrev gmB : PositiveTorus.Birational := gm

/-- The origin of `H(A^t)`: every positive function takes the tropical value `1` (the real `0`). -/
def origin (H : PositiveTorus) (A : Type) [AddCommGroup A] [LinearOrder A]
    [IsOrderedAddMonoid A] : H.Point (Tropical Aᵒᵈ) where
  toFun _ := 1
  map_add' _ _ _ _ := (Tropical.add_self 1).symm
  map_mul' _ _ _ _ := (mul_one 1).symm

/-- The coefficients of `1 ∈ ℚ[ℤⁿ]` are non-negative. -/
theorem coeff_one_nonneg (n : ℕ) (m : Fin n →₀ ℤ) : 0 ≤ (1 : 𝕃 n).coeff m := by
  rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs <;> norm_num

/-- The coefficients of `x_j` are non-negative. -/
theorem coeff_x_nonneg {n : ℕ} (j : Fin n) (m : Fin n →₀ ℤ) : 0 ≤ (𝕩 j).coeff m := by
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs <;> norm_num

/-- The coordinates of the identity chart of `𝔾_mⁿ` are the standard coordinates. -/
theorem coordinates_refl (n : ℕ) :
    (Scheme.PartialIso.refl (standardTorus n)).coordinates = algebraMap (𝕃 n) _ := by
  have key : ∀ {R S : CommRingCat} (f : R ⟶ S),
      (Scheme.ΓSpecIso R).inv ≫ (Spec.map f).appTop ≫ (Scheme.ΓSpecIso S).hom = f := by
    intro R S f; simp
  have h : (Scheme.PartialIso.refl (standardTorus n)).symm.toRationalMap.fromFunctionField =
      (standardTorus n).fromSpecStalk (genericPoint _) := by
    simp only [Scheme.RationalMap.fromFunctionField_toRationalMap,
      Scheme.PartialMap.fromSpecStalkOfMem]
    change (⊤ : (standardTorus n).Opens).fromSpecStalkOfMem (genericPoint _) _ ≫ 𝟙 _ ≫
      (⊤ : (standardTorus n).Opens).ι = _
    rw [Category.id_comp]
    exact Scheme.Opens.fromSpecStalkOfMem_ι _ _ _
  rw [Scheme.PartialIso.coordinates, h, Spec.fromSpecStalk_eq']
  exact congrArg CommRingCat.Hom.hom (key _)

/-- The identity chart exhibits `𝔾_m` as a positive atlas on `𝔾_m`.
Catalogue: qt-def-positive-atlas. -/
theorem exists_positiveAtlas_identityChart :
    ∃ A : PositiveAtlas (standardTorus 1) 1, ∀ α, A.chart α = .refl _ :=
  ⟨{ Index := Unit
     nonempty := inferInstance
     chart := fun _ => .refl _
     isPositiveFraction_coordinates := fun _ _ j => by
       rw [coordinates_refl]
       exact ⟨𝕩 j, 1, by simp, one_ne_zero, coeff_x_nonneg j, coeff_one_nonneg 1, by simp⟩
     exists_positive_basicOpen_le_domain := fun _ => ⟨1, one_ne_zero, coeff_one_nonneg 1, by
       rw [map_one, Scheme.basicOpen_one]
       exact (Scheme.PartialIso.refl _).toPartialMap.le_domain_toRationalMap⟩ }, fun _ => rfl⟩

/-- The one-chart positive atlas of `𝔾_mⁿ`: the identity chart. -/
def identityAtlas (n : ℕ) : PositiveAtlas (standardTorus n) n where
  Index := Unit
  nonempty := inferInstance
  chart _ := .refl _
  isPositiveFraction_coordinates _ _ j := by
    rw [coordinates_refl]
    exact ⟨𝕩 j, 1, by simp, one_ne_zero, coeff_x_nonneg j, coeff_one_nonneg n, by simp⟩
  exists_positive_basicOpen_le_domain _ := ⟨1, one_ne_zero, coeff_one_nonneg n, by
    rw [map_one, Scheme.basicOpen_one]
    exact (Scheme.PartialIso.refl _).toPartialMap.le_domain_toRationalMap⟩

/-- Test (FG Definition 1.3, Example 1): the positive space of a positive atlas has trivial
fundamental group; for the one-chart atlas of `𝔾_mⁿ` it is the torus `𝔾_mⁿ` itself.
Catalogue: qt-def-positive-space. -/
theorem toPositiveSpace_identityAtlas (n : ℕ) :
    (∀ (α : (identityAtlas n).toPositiveSpace.G) (γ : Aut α), γ = 1) ∧
      ∀ α, (identityAtlas n).toPositiveSpace.ψ.obj α = PositiveTorus.standard n :=
  ⟨fun _ _ => Iso.ext rfl, fun _ => rfl⟩

/-- The positive space of any positive atlas has trivial fundamental group (FG Example 1).
Catalogue: qt-def-positive-space. -/
theorem toPositiveSpace_aut_eq_one {Y : Scheme.{0}} [IrreducibleSpace Y] {n : ℕ}
    (A : PositiveAtlas Y n) (α : A.toPositiveSpace.G) (γ : Aut α) : γ = 1 :=
  Iso.ext rfl

/-- In the positive space of a positive atlas, the transition of the identity chart of `𝔾_mⁿ` to
itself is the identity of `ℚ(ℤⁿ)`.
Catalogue: qt-def-positive-space. -/
theorem identityAtlas_transition (n : ℕ) (x) : (identityAtlas n).transition () () x = x :=
  (identityAtlas n).transition_self () x

namespace Model

/-- `ℚ(Λ)` is the fraction field of `ℚ[Λ]`. -/
instance isFractionRing_latticeTorus (Λ : Type) [AddCommGroup Λ] [Module.Free ℤ Λ] :
    IsFractionRing (AddMonoidAlgebra ℚ Λ) (torusScheme ℚ Λ).functionField :=
  functionField_isFractionRing_of_affine (.of (AddMonoidAlgebra ℚ Λ))

/-- The inversion `x ↦ x⁻¹` of `𝔾_m` (`X^v ↦ X^{-v}`), the cluster `𝒳`-mutation of rank one. -/
def gmInversion : PositiveBirationalIso gm gm :=
  PositiveTorus.monomialIso (AddEquiv.neg ℤ)

/-- The inversion of `𝔾_m` is an involution. -/
theorem gmInversion_comp_self : (gmInversion ≫ gmInversion : gmB ⟶ gmB) = 𝟙 gmB := by
  refine PositiveBirationalIso.ext ?_
  change (latticeTorus.monomialPullback (AddEquiv.neg ℤ)).trans
      (latticeTorus.monomialPullback (AddEquiv.neg ℤ)) =
    RingEquiv.refl _
  have h : (AddMonoidAlgebra.domCongr ℚ ℚ (AddEquiv.neg ℤ)).toRingEquiv.trans
      (AddMonoidAlgebra.domCongr ℚ ℚ (AddEquiv.neg ℤ)).toRingEquiv = RingEquiv.refl _ := by
    ext x : 1
    exact (AddMonoidAlgebra.domCongr ℚ ℚ (AddEquiv.neg ℤ)).symm_apply_apply x
  rw [latticeTorus.monomialPullback, ← IsFractionRing.ringEquivOfRingEquiv_comp, h,
    IsFractionRing.ringEquivOfRingEquiv_refl]

/-- `ε^n ∈ ℝ((ε))` as a multiplicative map of `ℤ`. -/
def epsilonPow : Multiplicative ℤ →* HahnSeries ℤ ℝ where
  toFun n := HahnSeries.single n.toAdd 1
  map_one' := rfl
  map_mul' m n := by simp [HahnSeries.single_mul_single]

/-- `ℚ[ℤ] → ℝ((ε))`, `X^n ↦ ε^n`: substituting `x = ε`. -/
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

/-- `ℚ(x) → ℝ((ε))`, `x ↦ ε`, the point `x = ε` of `𝔾_m` over Laurent series. -/
def epsilonEmbedding : (torusScheme ℚ ℤ).functionField →+* HahnSeries ℤ ℝ :=
  IsFractionRing.lift (A := AddMonoidAlgebra ℚ ℤ) (K := (torusScheme ℚ ℤ).functionField)
    (L := HahnSeries ℤ ℝ) laurentEmbedding_injective

theorem leadingCoeff_laurentEmbedding_pos {a : AddMonoidAlgebra ℚ ℤ} (ha : a ≠ 0)
    (ha' : ∀ v, 0 ≤ a.coeff v) : 0 < (laurentEmbedding a).leadingCoeff := by
  have hne : laurentEmbedding a ≠ 0 := (map_ne_zero_iff _ laurentEmbedding_injective).2 ha
  have h0 := HahnSeries.leadingCoeff_ne_zero.2 hne
  rw [HahnSeries.leadingCoeff_eq, coeff_laurentEmbedding] at h0 ⊢
  exact lt_of_le_of_ne (by exact_mod_cast ha' _) (Ne.symm h0)

/-- A positive rational function takes a value in `ℝ_{>0}((ε))` at `x = ε`. -/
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

/-- No cancellation in `ℝ_{>0}((ε))`: the order of a sum is the minimum of the orders. -/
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

/-- `𝔾_m` with its lattice `ℤ` exposed to unification (`gm` is a plain `def`). -/
abbrev gmLattice : PositiveTorus := { Λ := ℤ }

theorem epsilonEmbedding_ne_zero (f : gmLattice.positiveFunctions) : epsilonEmbedding f.1 ≠ 0 :=
  HahnSeries.leadingCoeff_ne_zero.1 (leadingCoeff_epsilonEmbedding_pos f.2).ne'

/-- The point `f ↦ −deg f(ε)` of `gmLattice(ℤ^t)`. -/
def epsilonPointAux : gmLattice.Point (Tropical ℤᵒᵈ) where
  toFun f := Tropical.trop (OrderDual.toDual (-(epsilonEmbedding f.1).order))
  map_add' f g h e := by
    rw [e, map_add, order_add_of_leadingCoeff_pos (leadingCoeff_epsilonEmbedding_pos f.2)
      (leadingCoeff_epsilonEmbedding_pos g.2), ← Tropical.trop_min, ← max_neg_neg, toDual_max]
  map_mul' f g h e := by
    rw [e, map_mul, HahnSeries.order_mul (epsilonEmbedding_ne_zero f)
      (epsilonEmbedding_ne_zero g), ← Tropical.trop_add, neg_add]
    rfl

/-- The tropical point `−1 ∈ ℤ = 𝔾_m(ℤ^t)`: `f ↦ −deg f(ε)`, the valuation of the point `x = ε`
of `𝔾_m(ℝ_{>0}((ε)))` (FG §1.1: `ℝ_{>0}((ε)) → ℤ^t`). -/
def epsilonPoint : gm.Point (Tropical ℤᵒᵈ) :=
  epsilonPointAux

theorem laurentEmbedding_single (n : ℤ) :
    laurentEmbedding (AddMonoidAlgebra.single n 1) = HahnSeries.single n 1 := by
  change AddMonoidAlgebra.lift ℚ (HahnSeries ℤ ℝ) ℤ epsilonPow (AddMonoidAlgebra.single n 1) = _
  rw [AddMonoidAlgebra.lift_single, one_smul]
  rfl

/-- The value of `epsilonPointAux` on the coordinate `x = X^1` is `−1`. -/
theorem epsilonPointAux_character_one :
    epsilonPointAux.toFun (gmLattice.character (1 : ℤ)) =
      Tropical.trop (OrderDual.toDual (-1)) := by
  change Tropical.trop (OrderDual.toDual (-(epsilonEmbedding
    (algebraMap (AddMonoidAlgebra ℚ ℤ) _ (AddMonoidAlgebra.single 1 1))).order)) = _
  rw [epsilonEmbedding, IsFractionRing.lift_algebraMap, laurentEmbedding_single,
    HahnSeries.order_single one_ne_zero]

/-- The point is not the origin: its value on the coordinate `x = X^1` is `−1`, not `0`. -/
theorem epsilonPoint_character_one :
    epsilonPoint.toFun (gm.character (1 : ℤ)) = Tropical.trop (OrderDual.toDual (-1)) :=
  epsilonPointAux_character_one

end Model

/-- The one-object groupoid with automorphism group `ℤ/2` (`Bool` under `xor`). -/
def Z2 : Type := Unit

/-- The groupoid structure of `Z2`. -/
instance : Groupoid Z2 where
  Hom _ _ := Bool
  id _ := false
  comp a b := xor a b
  id_comp _ := Bool.false_xor _
  comp_id _ := Bool.xor_false _
  assoc a b c := Bool.xor_assoc a b c
  inv a := a
  inv_comp a := Bool.xor_self a
  comp_inv a := Bool.xor_self a

/-- `Z2` is connected. -/
instance : IsConnected Z2 :=
  IsConnected.of_induct (j₀ := ()) fun _ h0 _ _ => h0

/-- The object of `Z2`. -/
def Z2.pt : Z2 := ()

/-- The generator of `π₁(Z2) = ℤ/2`. -/
def z2Loop : Z2.pt ⟶ Z2.pt := (true : Bool)

/-- `𝔾_m` with `ℤ/2` acting by the inversion `x ↦ x⁻¹`: fundamental group `ℤ/2`. -/
def gmModInversion : PositiveSpace.{0} where
  G := Z2
  ψ :=
    { obj := fun _ => gmB
      map := fun {_ _} b => if b then Model.gmInversion else 𝟙 gmB
      map_id := fun _ => rfl
      map_comp := by
        rintro _ _ _ (_ | _) (_ | _)
        · exact (Category.id_comp _).symm
        · exact (Category.id_comp _).symm
        · exact (Category.comp_id _).symm
        · exact Model.gmInversion_comp_self.symm }

/-- The inversion moves the tropical point `ε ↦ −1`: its value on `X^1` becomes `+1`. -/
theorem epsilonPoint_map_inversion_ne :
    PositiveTorus.Point.map Model.gmInversion Model.epsilonPoint ≠ Model.epsilonPoint := by
  intro h
  have h1 := congrArg (fun l : gm.Point (Tropical ℤᵒᵈ) => l.toFun (gm.character (1 : ℤ))) h
  rw [Model.epsilonPoint_character_one] at h1
  change Model.epsilonPointAux.toFun ⟨latticeTorus.monomialPullback (AddEquiv.neg ℤ)
    (algebraMap (AddMonoidAlgebra ℚ ℤ) _ (AddMonoidAlgebra.single 1 1)), _⟩ = _ at h1
  change Tropical.trop (OrderDual.toDual (-(Model.epsilonEmbedding
    (latticeTorus.monomialPullback (AddEquiv.neg ℤ) (algebraMap (AddMonoidAlgebra ℚ ℤ) _
      (AddMonoidAlgebra.single 1 1)))).order)) = _ at h1
  rw [latticeTorus.monomialPullback_algebraMap, Model.epsilonEmbedding,
    IsFractionRing.lift_algebraMap]
    at h1
  rw [show AddMonoidAlgebra.domCongr ℚ ℚ (AddEquiv.neg ℤ) (AddMonoidAlgebra.single 1 1) =
      AddMonoidAlgebra.single (-1) 1 from AddMonoidAlgebra.domCongr_single _ _ _] at h1
  rw [Model.laurentEmbedding_single, HahnSeries.order_single one_ne_zero] at h1
  exact absurd (OrderDual.toDual.injective (Tropical.trop_injective h1)) (by decide)

namespace RankTwo

/-- Ring maps out of `ℚ[ℤⁿ]` agreeing on the coordinates `x_j` agree. -/
theorem laurent_ringHom_ext {n : ℕ} {S : Type*} [CommRing S] {f g : 𝕃 n →+* S}
    (h : ∀ j, f (𝕩 j) = g (𝕩 j)) : f = g := by
  classical
  refine AddMonoidAlgebra.ringHom_ext (fun q => ?_) (fun v => ?_)
  · exact RingHom.congr_fun (Subsingleton.elim (f.comp AddMonoidAlgebra.singleZeroRingHom)
      (g.comp AddMonoidAlgebra.singleZeroRingHom)) q
  let H : AddSubgroup (Fin n →₀ ℤ) :=
    { carrier := {v | f (.single v 1) = g (.single v 1)}
      zero_mem' := by
        change f (.single 0 1) = g (.single 0 1)
        rw [← AddMonoidAlgebra.one_def, map_one, map_one]
      add_mem' := fun {v w} hv hw => by
        change f (.single (v + w) 1) = g (.single (v + w) 1)
        rw [← one_mul (1 : ℚ), ← AddMonoidAlgebra.single_mul_single, map_mul, map_mul]
        exact congrArg₂ _ hv hw
      neg_mem' := fun {v} hv => by
        have e : (AddMonoidAlgebra.single v 1 : 𝕃 n) * .single (-v) 1 = 1 := by
          rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul,
            ← AddMonoidAlgebra.one_def]
        change f (.single (-v) 1) = g (.single (-v) 1)
        calc f (.single (-v) 1) = f (.single (-v) 1) * (g (.single v 1) * g (.single (-v) 1)) := by
              rw [← map_mul, e, map_one, mul_one]
          _ = g (.single (-v) 1) := by
              rw [← hv, ← mul_assoc, mul_comm (f _), ← map_mul, e, map_one, one_mul] }
  change v ∈ H
  induction v using Finsupp.induction_linear with
  | zero => exact H.zero_mem
  | add v w hv hw => exact H.add_mem hv hw
  | single j k =>
    rw [← Finsupp.smul_single_one]
    exact H.zsmul_mem (h j) k

/-- `1 + x`. -/
def u2 : 𝕃 2 := 1 + 𝕩 0

/-- `ℚ[ℤ²][(1 + x)⁻¹]`. -/
abbrev S2 : Type := Localization.Away u2

/-- The unit `x_j` of `ℚ[ℤ²][(1 + x)⁻¹]`. -/
def xUnit (j : Fin 2) : S2ˣ :=
  ⟨algebraMap _ _ (𝕩 j), algebraMap _ _ (AddMonoidAlgebra.single (-Finsupp.single j 1) 1 : 𝕃 2), by
    rw [← map_mul, AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul,
      ← AddMonoidAlgebra.one_def, map_one], by
    rw [← map_mul, AddMonoidAlgebra.single_mul_single, neg_add_cancel, one_mul,
      ← AddMonoidAlgebra.one_def, map_one]⟩

/-- The unit `1 + x`. -/
def uUnit : S2ˣ := (IsLocalization.Away.algebraMap_isUnit u2).unit

/-- `X^v ↦ x^{v₀} (y c)^{v₁}`. -/
def twistHom (c : S2ˣ) : Multiplicative (Fin 2 →₀ ℤ) →* S2 where
  toFun v := ((xUnit 0 ^ (v.toAdd 0) * (xUnit 1 * c) ^ (v.toAdd 1) : S2ˣ) : S2)
  map_one' := by simp
  map_mul' v w := by
    simp only [toAdd_mul, Finsupp.coe_add, Pi.add_apply, zpow_add, Units.val_mul]
    ring

/-- `x ↦ x, y ↦ y c` on `ℚ[ℤ²]`. -/
def twist (c : S2ˣ) : 𝕃 2 →+* S2 :=
  (AddMonoidAlgebra.lift ℚ S2 (Fin 2 →₀ ℤ) (twistHom c)).toRingHom

theorem twist_x (c : S2ˣ) (j : Fin 2) :
    twist c (𝕩 j) = if j = 0 then (xUnit 0 : S2) else xUnit 1 * c := by
  rw [twist, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AddMonoidAlgebra.lift_single,
    one_smul]
  fin_cases j <;> simp [twistHom]

theorem twist_u2 (c : S2ˣ) : twist c u2 = algebraMap _ _ u2 := by
  change twist c (1 + 𝕩 0) = algebraMap _ _ (1 + 𝕩 0)
  rw [map_add, map_one, twist_x, if_pos rfl, map_add, map_one]
  rfl

/-- The extension of `twist c` to `ℚ[ℤ²][(1 + x)⁻¹]`. -/
def twistLoc (c : S2ˣ) : S2 →+* S2 :=
  IsLocalization.Away.lift u2 (g := twist c) (by
    rw [twist_u2]; exact IsLocalization.Away.algebraMap_isUnit u2)

theorem twistLoc_algebraMap (c : S2ˣ) (a : 𝕃 2) :
    twistLoc c (algebraMap _ _ a) = twist c a :=
  IsLocalization.lift_eq _ _

theorem twistLoc_uUnit (c : S2ˣ) : twistLoc c (uUnit : S2) = uUnit := by
  change twistLoc c (algebraMap _ _ u2) = algebraMap _ _ u2
  rw [twistLoc_algebraMap, twist_u2]

theorem twistLoc_uUnit_inv (c : S2ˣ) : twistLoc c (↑uUnit⁻¹ : S2) = ↑uUnit⁻¹ := by
  calc twistLoc c (↑uUnit⁻¹ : S2) = twistLoc c ↑uUnit⁻¹ * (twistLoc c ↑uUnit * ↑uUnit⁻¹) := by
        rw [twistLoc_uUnit, Units.mul_inv, mul_one]
    _ = ↑uUnit⁻¹ := by rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]

theorem twistLoc_x (c : S2ˣ) (j : Fin 2) :
    twistLoc c (xUnit j : S2) = if j = 0 then (xUnit 0 : S2) else xUnit 1 * c :=
  (twistLoc_algebraMap c _).trans (twist_x c j)

theorem twistLoc_comp {c d : S2ˣ} (hd : twistLoc c (d : S2) = d) (hcd : c * d = 1) :
    (twistLoc c).comp (twistLoc d) = RingHom.id _ := by
  refine IsLocalization.ringHom_ext (Submonoid.powers u2) (laurent_ringHom_ext fun j => ?_)
  simp only [RingHom.comp_apply, RingHom.id_apply]
  change twistLoc c (twistLoc d (xUnit j)) = xUnit j
  rw [twistLoc_x]
  fin_cases j
  · simp [twistLoc_x]
  · simp only [Fin.mk_one, one_ne_zero, if_false, map_mul, twistLoc_x, hd, mul_assoc]
    rw [← Units.val_mul, hcd, Units.val_one, mul_one]

/-- `x ↦ x, y ↦ y(1 + x)` on `ℚ[ℤ²][(1 + x)⁻¹]`. -/
def rankTwoLoc : S2 ≃+* S2 :=
  RingEquiv.ofRingHom (twistLoc uUnit) (twistLoc uUnit⁻¹)
    (twistLoc_comp (twistLoc_uUnit_inv _) (mul_inv_cancel _))
    (twistLoc_comp (twistLoc_uUnit _) (inv_mul_cancel _))

/-- The function field `ℚ(x, y)` of `𝔾_m²`. -/
abbrev K2 : Type := (torusScheme ℚ (Fin 2 →₀ ℤ)).functionField

theorem u2_ne_zero : u2 ≠ 0 := by
  intro h
  have h0 := congrArg (fun a : 𝕃 2 => a.coeff 0) h
  simp only [u2, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.one_def,
    AddMonoidAlgebra.coeff_single, Finsupp.add_apply, AddMonoidAlgebra.coeff_zero,
    Finsupp.coe_zero, Pi.zero_apply] at h0
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Finsupp.single_ne_zero.mpr one_ne_zero).symm,
    add_zero] at h0
  exact one_ne_zero h0

theorem isUnit_algebraMap_u2 : IsUnit (algebraMap (𝕃 2) K2 u2) :=
  isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 u2_ne_zero)

instance : Algebra S2 K2 :=
  (IsLocalization.Away.lift u2 (g := algebraMap (𝕃 2) K2) isUnit_algebraMap_u2).toAlgebra

instance : IsScalarTower (𝕃 2) S2 K2 :=
  IsScalarTower.of_algebraMap_eq fun _ => (IsLocalization.lift_eq _ _).symm

instance : IsFractionRing S2 K2 :=
  IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers u2) S2 K2

/-- `x ↦ x, y ↦ y(1 + x)` on `ℚ(x, y)`. -/
def rankTwoPullback : K2 ≃+* K2 := IsFractionRing.ringEquivOfRingEquiv rankTwoLoc

theorem rankTwoPullback_algebraMap (a : 𝕃 2) :
    rankTwoPullback (algebraMap _ _ a) = algebraMap S2 K2 (twist uUnit a) := by
  rw [IsScalarTower.algebraMap_apply (𝕃 2) S2 K2, rankTwoPullback,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  exact congrArg _ (twistLoc_algebraMap _ _)

theorem rankTwoPullback_x0 :
    rankTwoPullback (algebraMap _ _ (𝕩 (0 : Fin 2))) = algebraMap _ _ (𝕩 (0 : Fin 2)) := by
  rw [rankTwoPullback_algebraMap, twist_x, if_pos rfl]
  exact (IsScalarTower.algebraMap_apply (𝕃 2) S2 K2 _).symm

theorem rankTwoPullback_x1 : rankTwoPullback (algebraMap _ _ (𝕩 (1 : Fin 2))) =
    algebraMap _ _ (𝕩 (1 : Fin 2)) * (1 + algebraMap _ _ (𝕩 (0 : Fin 2))) := by
  rw [rankTwoPullback_algebraMap, twist_x, if_neg (by decide), map_mul]
  change algebraMap S2 K2 (algebraMap _ _ (𝕩 (1 : Fin 2))) *
    algebraMap S2 K2 (algebraMap _ _ u2) = _
  rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, u2, map_add, map_one]

theorem algebraMap_x_mem (j : Fin 2) :
    algebraMap (𝕃 2) K2 (𝕩 j) ∈ latticeTorus.positiveRationalFunctions (Fin 2 →₀ ℤ) :=
  ((PositiveTorus.standard 2).character (Finsupp.single j 1)).2

theorem coeff_u2_nonneg (m : Fin 2 →₀ ℤ) : 0 ≤ u2.coeff m := by
  simp only [u2, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.one_def,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs <;> norm_num

theorem one_add_x0_mem : (1 + algebraMap (𝕃 2) K2 (𝕩 (0 : Fin 2))) ∈
    latticeTorus.positiveRationalFunctions (Fin 2 →₀ ℤ) := by
  refine ⟨u2, 1, u2_ne_zero, one_ne_zero, coeff_u2_nonneg, fun m => ?_, ?_⟩
  · simp only [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> norm_num
  · rw [map_one, mul_one, u2, map_add, map_one]

theorem one_add_x0_ne_zero : (1 + algebraMap (𝕃 2) K2 (𝕩 (0 : Fin 2))) ≠ 0 :=
  latticeTorus.ne_zero_of_mem_positiveRationalFunctions one_add_x0_mem

theorem rankTwoPullback_symm_x1 : rankTwoPullback.symm (algebraMap _ _ (𝕩 (1 : Fin 2))) =
    algebraMap _ _ (𝕩 (1 : Fin 2)) * (1 + algebraMap _ _ (𝕩 (0 : Fin 2)))⁻¹ := by
  rw [RingEquiv.symm_apply_eq, map_mul, map_inv₀, map_add, map_one, rankTwoPullback_x0,
    rankTwoPullback_x1, mul_assoc, mul_inv_cancel₀ one_add_x0_ne_zero, mul_one]

/-- `x ↦ x, y ↦ y(1 + x)`, a positive birational automorphism of `𝔾_m²`. -/
def rankTwoIso : PositiveBirationalIso (PositiveTorus.standard 2) (PositiveTorus.standard 2) where
  pullback := rankTwoPullback
  mapsTo_pullback := latticeTorus.mapsTo_positiveRationalFunctions_of_basis
    rankTwoPullback.toRingHom <| Fin.forall_fin_two.mpr
      ⟨by
        change rankTwoPullback _ ∈ _
        rw [rankTwoPullback_x0]; exact algebraMap_x_mem 0,
      by
        change rankTwoPullback _ ∈ _
        rw [rankTwoPullback_x1]
        exact latticeTorus.mul_mem_positiveRationalFunctions (algebraMap_x_mem 1) one_add_x0_mem⟩
  mapsTo_pullback_symm := latticeTorus.mapsTo_positiveRationalFunctions_of_basis
    rankTwoPullback.symm.toRingHom <| Fin.forall_fin_two.mpr
      ⟨by
        change rankTwoPullback.symm _ ∈ _
        rw [rankTwoPullback.symm_apply_eq.mpr rankTwoPullback_x0.symm]
        exact algebraMap_x_mem 0,
      by
        change rankTwoPullback.symm _ ∈ _
        rw [rankTwoPullback_symm_x1]
        exact latticeTorus.mul_mem_positiveRationalFunctions (algebraMap_x_mem 1)
          (latticeTorus.inv_mem_positiveRationalFunctions one_add_x0_mem)⟩

/-- The coordinate `l(X^v) ∈ A` of a tropical point. -/
def coord {H : PositiveTorus} {A : Type} [AddCommGroup A] [LinearOrder A] [IsOrderedAddMonoid A]
    (l : H.Point (Tropical Aᵒᵈ)) (v : H.Λ) : A :=
  OrderDual.ofDual (Tropical.untrop (l.toFun (H.character v)))

/-- `𝔾_m²` as an object of the groupoid of positive birational isomorphisms. -/
abbrev std2B : PositiveTorus.Birational := PositiveTorus.standard 2

/-- The chart maps of the two-chart space: `true ↦ ψ`, `false ↦ 𝟙`. -/
def chartMap : Bool → (std2B ⟶ std2B)
  | true => rankTwoIso
  | false => 𝟙 std2B

/-- `𝔾_m²` with two charts glued by `x ↦ x, y ↦ y(1 + x)` (from chart `true` to chart `false`). -/
def rankTwoSpace : PositiveSpace.{0} where
  G := Chaotic Bool
  ψ :=
    { obj := fun _ => std2B
      map := fun {a b} _ => chartMap a ≫ Groupoid.inv (chartMap b)
      map_id := fun a => Groupoid.comp_inv (chartMap a)
      map_comp := fun {a b c} _ _ => by
        rw [Category.assoc, ← Category.assoc (Groupoid.inv (chartMap b)), Groupoid.inv_comp,
          Category.id_comp] }

/-- The evaluation `x ↦ -1, y ↦ 1` of `ℚ[ℤ²]`. -/
def evalNegOne : 𝕃 2 →+* ℚ :=
  (AddMonoidAlgebra.lift ℚ ℚ (Fin 2 →₀ ℤ)
    { toFun := fun v => (-1 : ℚ) ^ (v.toAdd 0)
      map_one' := by simp
      map_mul' := fun v w => by simp [zpow_add₀] }).toRingHom

theorem evalNegOne_u2 : evalNegOne u2 = 0 := by
  simp [evalNegOne, u2, AddMonoidAlgebra.lift_single]

end RankTwo

/-- Exclusion: a torus of infinite rank (lattice `ℤ^(ℕ)`) is not an object of `Pos`.
Catalogue: qt-def-positive-space. -/
theorem not_exists_infiniteRank : ¬ ∃ H : PositiveTorus, Nonempty (H.Λ ≃+ (ℕ →₀ ℤ)) := by
  rintro ⟨H, ⟨e⟩⟩
  have : Module.Finite ℤ (ℕ →₀ ℤ) := Module.Finite.equiv e.toIntLinearEquiv
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℤ) (ι := ℕ))
  exact not_finite ℕ

/-- A space with non-trivial fundamental group acting non-trivially: in `𝔾_m / (ℤ/2)` the loop is
sent to the inversion, not to the identity.
Catalogue: qt-def-positive-space. -/
theorem gmModInversion_map_loop_ne_id : gmModInversion.ψ.map z2Loop ≠ 𝟙 _ := by
  intro h
  apply epsilonPoint_map_inversion_ne
  change PositiveTorus.Point.map (gmModInversion.ψ.map z2Loop) Model.epsilonPoint = _
  rw [h]
  rfl

/-- Test (FG Definition 1.3, Example 2): a `Γ`-equivariant positive atlas gives a positive space
`X` with a functor from the coordinate groupoid of `A` (bijective on objects, carrying the
transitions of `A`), fundamental group `Γ` at every chart, and the loop `γ` at `α` sent to the
monomial isomorphism `i_{e⁻¹}` of `IsEquivariant` followed by the transition from `γα` to `α`.
Catalogue: qt-def-positive-space. -/
theorem toPositiveSpace_equivariant_test {Y : Scheme.{0}} [IrreducibleSpace Y] {n : ℕ}
    (A : PositiveAtlas Y n) (Γ : Type) [Group Γ] [MulAction Γ A.Index] (ρ : Γ →* Aut Y)
    (hA : A.IsEquivariant Γ ρ) :
    ∃ (X : PositiveSpace.{0}) (F : A.toPositiveSpace.G ⥤ X.G)
      (hobj : ∀ α, X.ψ.obj (F.obj α) = (PositiveTorus.standard n : PositiveTorus.Birational))
      (φ : ∀ α, Aut (F.obj α) ≃* Γ),
      Function.Bijective F.obj ∧ F ⋙ X.ψ = A.toPositiveSpace.ψ ∧
      ∀ (γ : Γ) (α : A.toPositiveSpace.G), ∃ e : (Fin n →₀ ℤ) ≃+ (Fin n →₀ ℤ),
        ((A.chart α.as).trans (.ofIso (ρ γ))).coordinates =
          (A.chart (γ • α.as)).coordinates.comp
            (AddMonoidAlgebra.domCongr ℚ ℚ e).toRingEquiv.toRingHom ∧
        X.ψ.map ((φ α).symm γ).hom = eqToHom (hobj α) ≫
          (show @Quiver.Hom PositiveTorus.Birational _ (PositiveTorus.standard n)
            (PositiveTorus.standard n) from PositiveTorus.monomialIso e.symm) ≫
          (show @Quiver.Hom PositiveTorus.Birational _ (PositiveTorus.standard n)
            (PositiveTorus.standard n) from A.transitionIso (γ • α.as) α.as) ≫
          eqToHom (hobj α).symm := by
  let X := A.toPositiveSpaceOfEquivariant hA
  let F : A.toPositiveSpace.G ⥤ X.G :=
    { obj := fun α => (α, SingleObj.star Γ)
      map := fun f => (f, (1 : Γ))
      map_comp := fun _ _ => Prod.ext rfl (mul_one (1 : Γ)).symm }
  let φ : ∀ α, Aut (F.obj α) ≃* Γ := fun α =>
    { toFun := fun i => show Γ from i.hom.2
      invFun := fun γ => ⟨(⟨⟩, γ), (⟨⟩, γ⁻¹), Prod.ext rfl (inv_mul_cancel γ),
        Prod.ext rfl (mul_inv_cancel γ)⟩
      left_inv := fun _ => Iso.ext rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  refine ⟨X, F, fun _ => rfl, φ, ⟨fun _ _ h => congrArg Prod.fst h, fun p => ⟨p.1, rfl⟩⟩, ?_,
    fun γ α => ⟨(hA γ α.as).choose, (hA γ α.as).choose_spec, ?_⟩⟩
  · refine CategoryTheory.Functor.ext (fun _ => rfl) fun a b _ => ?_
    exact PositiveBirationalIso.ext <| RingEquiv.ext fun x =>
      A.monomialPullback_transition_of_one (map_one ρ) (hA 1 a.as).choose_spec b.as x
  · exact PositiveBirationalIso.ext (RingEquiv.ext fun _ => rfl)

/-- The rank-zero torus `Spec ℚ`. -/
abbrev rankZero : PositiveTorus := { Λ := PUnit }

/-- Degenerate case: the rank-zero torus (a point, `Q₊ = ℚ_{>0}`) has only the identity as a
positive birational automorphism, so every positive space of rank zero has trivial transitions.
Catalogue: qt-def-positive-space. -/
theorem rankZero_pullback_eq_refl (ψ : PositiveBirationalIso rankZero rankZero) :
    ψ.pullback = RingEquiv.refl _ := by
  let K := (torusScheme ℚ rankZero.Λ).functionField
  let ι : AddMonoidAlgebra ℚ rankZero.Λ →+* K := algebraMap _ _
  have h : ψ.pullback.toRingHom.comp ι = (RingHom.id K).comp ι := by
    refine AddMonoidAlgebra.ringHom_ext (fun r => ?_) (fun m => ?_)
    · exact RingHom.congr_fun (Subsingleton.elim
        ((ψ.pullback.toRingHom.comp ι).comp AddMonoidAlgebra.singleZeroRingHom)
        (((RingHom.id K).comp ι).comp AddMonoidAlgebra.singleZeroRingHom)) r
    · obtain rfl : m = 0 := Subsingleton.elim _ _
      change ψ.pullback (ι (AddMonoidAlgebra.single 0 1)) = ι (AddMonoidAlgebra.single 0 1)
      rw [← AddMonoidAlgebra.one_def, map_one, map_one]
  have := IsLocalization.ringHom_ext (nonZeroDivisors (AddMonoidAlgebra ℚ rankZero.Λ)) h
  exact RingEquiv.ext fun x => RingHom.congr_fun this x

section PositiveRationalMap

variable {H₁ H₂ : PositiveTorus} (f : (torusScheme ℚ H₁.Λ).RationalMap (torusScheme ℚ H₂.Λ))

/-- `f^* : ℚ[Λ₂] → ℚ(Λ₁)`, the pullback of a rational map of tori at the generic point. -/
abbrev ratPullback : AddMonoidAlgebra ℚ H₂.Λ →+* (torusScheme ℚ H₁.Λ).functionField :=
  (Spec.preimage f.fromFunctionField).hom

/-- A positive function `g` is `a / b`, with `a, b ≠ 0` Laurent polynomials with coefficients
`≥ 0`. -/
theorem positiveFunctions_rep (g : H₂.positiveFunctions) :
    ∃ a b : AddMonoidAlgebra ℚ H₂.Λ, a ≠ 0 ∧ b ≠ 0 ∧ (∀ v, 0 ≤ a.coeff v) ∧
      (∀ v, 0 ≤ b.coeff v) ∧ (g : (torusScheme ℚ H₂.Λ).functionField) * algebraMap _ _ b =
        algebraMap _ _ a :=
  g.2

/-- `f^*(a) / f^*(b)` for the chosen representation `g = a / b`. -/
def ratPullbackValue (g : H₂.positiveFunctions) : (torusScheme ℚ H₁.Λ).functionField :=
  ratPullback f (positiveFunctions_rep g).choose /
    ratPullback f (positiveFunctions_rep g).choose_spec.choose

variable {f} (hf : latticeTorus.IsPositiveRationalMap f)
include hf

theorem ratPullback_mem {a : AddMonoidAlgebra ℚ H₂.Λ} (ha : a ≠ 0) (ha' : ∀ v, 0 ≤ a.coeff v) :
    ratPullback f a ∈ latticeTorus.positiveRationalFunctions H₁.Λ :=
  latticeTorus.map_mem_positiveRationalFunctions _ hf ha ha'

theorem ratPullback_ne_zero {b : AddMonoidAlgebra ℚ H₂.Λ} (hb : b ≠ 0)
    (hb' : ∀ v, 0 ≤ b.coeff v) : ratPullback f b ≠ 0 :=
  latticeTorus.ne_zero_of_mem_positiveRationalFunctions (ratPullback_mem hf hb hb')

omit hf in
/-- Two representations `g = a₀ / b₀ = a / b` give `f^*(a₀) / f^*(b₀) = f^*(a) / f^*(b)`. -/
theorem ratPullback_div_eq_div (g : (torusScheme ℚ H₂.Λ).functionField)
    {a₀ b₀ a b : AddMonoidAlgebra ℚ H₂.Λ} (hb₀ : ratPullback f b₀ ≠ 0) (hb : ratPullback f b ≠ 0)
    (h₀ : g * algebraMap _ _ b₀ = algebraMap _ _ a₀) (h : g * algebraMap _ _ b = algebraMap _ _ a) :
    ratPullback f a₀ / ratPullback f b₀ = ratPullback f a / ratPullback f b := by
  have e : a₀ * b = a * b₀ := by
    apply IsFractionRing.injective (AddMonoidAlgebra ℚ H₂.Λ) (torusScheme ℚ H₂.Λ).functionField
    rw [map_mul, map_mul, ← h₀, ← h]
    ring
  rw [div_eq_div_iff hb₀ hb, ← map_mul, ← map_mul, e]

/-- Well defined on `Q₊`: `f^*(a) / f^*(b)` does not depend on the representation `g = a / b`. -/
theorem ratPullbackValue_eq (g : H₂.positiveFunctions) {a b : AddMonoidAlgebra ℚ H₂.Λ}
    (hb : ratPullback f b ≠ 0)
    (h : (g : (torusScheme ℚ H₂.Λ).functionField) * algebraMap _ _ b = algebraMap _ _ a) :
    ratPullbackValue f g = ratPullback f a / ratPullback f b := by
  obtain ⟨-, hb₀, -, hb₀', h₀⟩ := (positiveFunctions_rep g).choose_spec.choose_spec
  exact ratPullback_div_eq_div _ (ratPullback_ne_zero hf hb₀ hb₀') hb h₀ h

/-- The morphism `f^* : Q₊(Λ₂) → Q₊(Λ₁)` of `Pos` of a positive rational map `f`
(`latticeTorus.IsPositiveRationalMap`): `a / b ↦ f^*(a) / f^*(b)`. -/
def positiveMapOfIsPositiveRationalMap : PositiveMap H₁ H₂ where
  pullback g := ⟨ratPullbackValue f g, by
    obtain ⟨ha, hb, ha', hb', -⟩ := (positiveFunctions_rep g).choose_spec.choose_spec
    rw [ratPullbackValue, div_eq_mul_inv]
    exact latticeTorus.mul_mem_positiveRationalFunctions (ratPullback_mem hf ha ha')
      (latticeTorus.inv_mem_positiveRationalFunctions (ratPullback_mem hf hb hb'))⟩
  map_add' g₁ g₂ g e := by
    obtain ⟨a₁, b₁, -, hb₁, -, hb₁', h₁⟩ := positiveFunctions_rep g₁
    obtain ⟨a₂, b₂, -, hb₂, -, hb₂', h₂⟩ := positiveFunctions_rep g₂
    have n₁ := ratPullback_ne_zero hf hb₁ hb₁'
    have n₂ := ratPullback_ne_zero hf hb₂ hb₂'
    change ratPullbackValue f g = ratPullbackValue f g₁ + ratPullbackValue f g₂
    rw [ratPullbackValue_eq hf g (a := a₁ * b₂ + a₂ * b₁) (b := b₁ * b₂)
        (by rw [map_mul]; exact mul_ne_zero n₁ n₂)
        (by rw [e, map_add, map_mul, map_mul, map_mul, ← h₁, ← h₂]; ring),
      ratPullbackValue_eq hf g₁ n₁ h₁, ratPullbackValue_eq hf g₂ n₂ h₂, map_add, map_mul, map_mul,
      map_mul, div_add_div _ _ n₁ n₂]
    ring
  map_mul' g₁ g₂ g e := by
    obtain ⟨a₁, b₁, -, hb₁, -, hb₁', h₁⟩ := positiveFunctions_rep g₁
    obtain ⟨a₂, b₂, -, hb₂, -, hb₂', h₂⟩ := positiveFunctions_rep g₂
    have n₁ := ratPullback_ne_zero hf hb₁ hb₁'
    have n₂ := ratPullback_ne_zero hf hb₂ hb₂'
    change ratPullbackValue f g = ratPullbackValue f g₁ * ratPullbackValue f g₂
    rw [ratPullbackValue_eq hf g (a := a₁ * a₂) (b := b₁ * b₂)
        (by rw [map_mul]; exact mul_ne_zero n₁ n₂)
        (by rw [e, map_mul, map_mul, mul_mul_mul_comm, h₁, h₂]),
      ratPullbackValue_eq hf g₁ n₁ h₁, ratPullbackValue_eq hf g₂ n₂ h₂, map_mul, map_mul,
      div_mul_div_comm]

/-- Agreement of `Pos` with the library's positive rational maps: every rational map `f` of tori
with `latticeTorus.IsPositiveRationalMap f` gives a morphism of `Pos` whose pullback sends each
character `X^v` to `f^*(X^v) = (Spec.preimage f.fromFunctionField).hom (X^v)`.
Catalogue: qt-def-positive-space. -/
theorem exists_positiveMap_of_isPositiveRationalMap :
    ∃ ψ : PositiveMap H₁ H₂, ∀ v : H₂.Λ,
      (ψ.pullback (H₂.character v) : (torusScheme ℚ H₁.Λ).functionField) =
        (Spec.preimage f.fromFunctionField).hom (AddMonoidAlgebra.single v 1) := by
  refine ⟨positiveMapOfIsPositiveRationalMap hf, fun v => ?_⟩
  change ratPullbackValue f _ = _
  rw [ratPullbackValue_eq hf _ (a := .single v 1) (b := 1) (by rw [map_one]; exact one_ne_zero)
    (by rw [map_one, mul_one]; rfl), map_one, div_one]

end PositiveRationalMap

section Points

variable {P : Type} [ClusterAlgebra.CoefficientSemifield P]

/-- Every chart map `H_α(P) → X(P)` is a bijection.
Catalogue: qt-def-p-points-x-p-of-a-positive-space. -/
theorem ofChart_bijective (X : PositiveSpace.{0}) {α α₀ : X.G} (f : α ⟶ α₀) :
    Function.Bijective (X.ofChart (P := P) f) :=
  ((X.pointsFunctor P).mapIso (asIso f)).toEquiv.bijective

/-- Any two charts of a positive space are joined by a change of coordinates. -/
theorem positiveSpace_nonempty_hom (X : PositiveSpace.{0}) (α β : X.G) : Nonempty (α ⟶ β) := by
  induction isPreconnected_zigzag (J := X.G) α β with
  | refl => exact ⟨𝟙 α⟩
  | tail _ hz ih =>
    obtain ⟨f⟩ := ih
    rcases hz with ⟨⟨g⟩⟩ | ⟨⟨g⟩⟩
    · exact ⟨f ≫ g⟩
    · exact ⟨f ≫ Groupoid.inv g⟩

/-- Reversing a change of coordinates inverts the birational isomorphism of the coordinate tori:
pulling back along `f` and then along its inverse returns every rational function. -/
theorem positiveSpace_map_inv (X : PositiveSpace.{0}) {α β : X.G} (f : α ⟶ β) :
    X.ψ.map (Groupoid.inv f) = Groupoid.inv (X.ψ.map f) := by
  simp only [Groupoid.inv_eq_inv]
  exact Functor.map_inv X.ψ f

/-- The empty groupoid, in which any two objects are joined vacuously, gives a positive space. -/
theorem exists_positiveSpace_isEmpty : ∃ X : PositiveSpace.{0}, IsEmpty X.G :=
  letI : IsPreconnected (Chaotic PEmpty.{1}) :=
    zigzag_isPreconnected fun a b => Zigzag.of_hom (Chaotic.hom a b)
  ⟨{ G := Chaotic PEmpty.{1}
     ψ := (Functor.const _).obj (show PositiveTorus.Birational from gm) },
    inferInstanceAs (IsEmpty PEmpty.{1})⟩

/-- Read along the identity, a point of the base chart is itself. -/
theorem ofChart_id (X : PositiveSpace.{0}) (α : X.G) (l : (X.ψ.obj α).Point P) :
    X.ofChart (𝟙 α) l = l := by
  change (X.pointsFunctor P).map (𝟙 α) l = l
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- For any base chart, `X(P)` is identified with `H_α(P)` for every chart `α`.
Catalogue: qt-def-p-points-x-p-of-a-positive-space. -/
theorem points_equiv_chart (X : PositiveSpace.{0}) (α₀ α : X.G) :
    Nonempty ((X.ψ.obj α).Point P ≃ X.points α₀ P) := by
  obtain ⟨f⟩ := positiveSpace_nonempty_hom X α α₀
  exact ⟨((X.pointsFunctor P).mapIso (asIso f)).toEquiv⟩

/-- The points at a base chart are the points of all charts glued along a coherent system of
transitions: for morphisms `t α : α ⟶ α₀`, every point comes from a chart, and `h ∈ H_α(P)`,
`h' ∈ H_β(P)` give the same one just when the transition from `α` to `β` takes `h` to `h'`.
Catalogue: qt-def-p-points-x-p-of-a-positive-space. -/
theorem ofChart_glue (X : PositiveSpace.{0}) (α₀ : X.G) (t : ∀ α, α ⟶ α₀) :
    Function.Surjective
        (fun a : Σ α, (X.ψ.obj α).Point P => X.ofChart (t a.1) a.2) ∧
      ∀ (α β : X.G) (h : (X.ψ.obj α).Point P) (h' : (X.ψ.obj β).Point P),
        X.ofChart (t α) h = X.ofChart (t β) h' ↔
          PositiveTorus.Point.map (X.ψ.map (t α ≫ Groupoid.inv (t β))) h = h' := by
  refine ⟨fun y => ?_, fun α β h h' => ?_⟩
  · obtain ⟨l, hl⟩ := (ofChart_bijective X (t α₀)).2 y
    exact ⟨⟨α₀, l⟩, hl⟩
  · have key : X.ofChart (t β) (PositiveTorus.Point.map (X.ψ.map (t α ≫ Groupoid.inv (t β))) h) =
        X.ofChart (t α) h := by
      change (X.pointsFunctor P).map (t β)
        ((X.pointsFunctor P).map (t α ≫ Groupoid.inv (t β)) h) = (X.pointsFunctor P).map (t α) h
      exact (CategoryTheory.Functor.map_comp_apply (X.pointsFunctor P)
          (t α ≫ Groupoid.inv (t β)) (t β) h).symm.trans
        (by rw [Category.assoc, Groupoid.inv_comp, Category.comp_id])
    exact ⟨fun e => (ofChart_bijective X (t β)).1 (key.trans e), fun e => by rw [← e, key]⟩

/-- A morphism of positive spaces, given by a functor `μ` of the coordinate groupoids and a natural
transformation `m` of the tori, induces one map of points: in every chart it is the map of points of
`m` there. For a cluster ensemble this is the map `p : A(P) → X(P)`.
Catalogue: qt-def-p-points-x-p-of-a-positive-space. -/
theorem existsUnique_pointsMap {A X : PositiveSpace.{0}} (μ : A.G ⥤ X.G)
    (m : A.ψ ⋙ PositiveTorus.Birational.toPos ⟶ μ ⋙ X.ψ ⋙ PositiveTorus.Birational.toPos)
    (α₀ : A.G) :
    ∃! p : A.points α₀ P → X.points (μ.obj α₀) P,
      ∀ (α : A.G) (f : α ⟶ α₀) (l : (A.ψ.obj α).Point P),
        p (A.ofChart f l) = X.ofChart (μ.map f) (PositiveTorus.Point.mapPos (m.app α) l) := by
  refine ⟨PositiveTorus.Point.mapPos (m.app α₀), fun α f l =>
    congrArg (fun F => PositiveTorus.Point.mapPos F l) (m.naturality f),
    fun q hq => funext fun l => ?_⟩
  refine (congrArg q (ofChart_id A α₀ l).symm).trans ((hq α₀ (𝟙 α₀) l).trans ?_)
  rw [μ.map_id]
  exact ofChart_id X _ _

/-- In `𝔾_m / (ℤ/2)` the chart map through the loop is a bijection `𝔾_m(P) → X(P)`.
Catalogue: qt-def-p-points-x-p-of-a-positive-space. -/
theorem ofChart_bijective_gmModInversion :
    Function.Bijective (gmModInversion.ofChart (P := P) z2Loop) :=
  ofChart_bijective gmModInversion z2Loop

/-- The fundamental group `ℤ/2` of `𝔾_m / (ℤ/2)` acts non-trivially on `X(ℤ^t)`: the loop moves the
tropical point `x = ε`.
Catalogue: qt-def-p-points-x-p-of-a-positive-space. -/
theorem exists_smul_ne_gmModInversion :
    ∃ (γ : @Aut gmModInversion.G _ Z2.pt) (l : gmModInversion.points Z2.pt (Tropical ℤᵒᵈ)),
      gmModInversion.fundamentalGroupAction Z2.pt _ γ l ≠ l :=
  ⟨⟨z2Loop, z2Loop, rfl, rfl⟩, Model.epsilonPoint, epsilonPoint_map_inversion_ne⟩

/-- In `θ(G, H)`, reading `l` along any two morphisms `f, g : j ⟶ α₀` gives the same point.
Catalogue: qt-def-p-points-x-p-of-a-positive-space. -/
theorem tautological_ofChart_eq (G : Type) [Groupoid.{0} G] [IsConnected G] (H : PositiveTorus)
    {j α₀ : G} (f g : j ⟶ α₀) (l : H.Point P) :
    (PositiveSpace.tautological G H).ofChart f l = (PositiveSpace.tautological G H).ofChart g l :=
  rfl

/-- `X(P) = H(P)` for `θ(G, H)`, `G` connected: every chart map `H(P) → X(P)` is a bijection.
Catalogue: qt-def-as-a-tautological-positive-space-functor. -/
theorem ofChart_bijective_tautological (G : Type) [Groupoid.{0} G] [IsConnected G]
    (H : PositiveTorus) {α α₀ : G} (f : α ⟶ α₀) :
    Function.Bijective (fun l : H.Point P => (PositiveSpace.tautological G H).ofChart f l) :=
  ofChart_bijective (P := P) (PositiveSpace.tautological G H) f

/-- For a single torus `H` over the trivial groupoid, `X(P)` recovers `H(P)`.
Catalogue: qt-def-p-points-x-p-of-a-positive-space. -/
theorem ofChart_bijective_trivial (H : PositiveTorus) :
    Function.Bijective (fun l : H.Point P =>
      (PositiveSpace.tautological (Chaotic Unit) H).ofChart (𝟙 (Chaotic.of ())) l) :=
  ofChart_bijective_tautological (Chaotic Unit) H _

/-- Two charts, one point: in `θ(Chaotic Bool, H)` the charts `true` and `false` give the same
point of `X(P)` (base chart `false`).
Catalogue: qt-def-p-points-x-p-of-a-positive-space. -/
theorem ofChart_true_eq_false (H : PositiveTorus) (l : H.Point P) :
    (PositiveSpace.tautological (Chaotic Bool) H).ofChart (Chaotic.hom (.of true) (.of false)) l =
      (PositiveSpace.tautological (Chaotic Bool) H).ofChart (𝟙 (Chaotic.of false)) l :=
  rfl

end Points

/-- `L(X) ⊆ ℚ[Λ_α]` for every positive space (the identity of `α` is among the transitions).
Catalogue: qt-con-prescheme-of-a-positive-space-and-its-ring-of-universally-la. -/
theorem universallyLaurent_le (X : PositiveSpace.{0}) (α : X.G) :
    X.universallyLaurent α ≤
      (algebraMap (AddMonoidAlgebra ℚ (X.ψ.obj α).Λ)
        (torusScheme ℚ (X.ψ.obj α).Λ).functionField).range := by
  intro F hF
  simp only [PositiveSpace.universallyLaurent, Subring.mem_iInf, Subring.mem_comap] at hF
  have h := hF α (𝟙 α)
  rwa [X.ψ.map_id] at h

/-- Agreement: for `θ(G, H)` every transition is the identity, so `L(X)` is `ℚ[Λ]` itself.
Catalogue: qt-con-prescheme-of-a-positive-space-and-its-ring-of-universally-la. -/
theorem universallyLaurent_tautological (G : Type) [Groupoid.{0} G] [IsConnected G]
    (H : PositiveTorus) (α : G) :
    (PositiveSpace.tautological G H).universallyLaurent α =
      (algebraMap (AddMonoidAlgebra ℚ H.Λ) (torusScheme ℚ H.Λ).functionField).range := by
  ext F
  simp only [PositiveSpace.universallyLaurent, Subring.mem_iInf, Subring.mem_comap]
  exact ⟨fun h => h α (𝟙 α), fun h _ _ => h⟩

/-- A non-identity transition: for `𝔾_m / (ℤ/2)` the inversion preserves Laurent polynomials, so
`L(X) = ℚ[x^{±1}]`.
Catalogue: qt-con-prescheme-of-a-positive-space-and-its-ring-of-universally-la. -/
theorem universallyLaurent_gmModInversion :
    gmModInversion.universallyLaurent Z2.pt =
      (algebraMap (AddMonoidAlgebra ℚ ℤ) (torusScheme ℚ ℤ).functionField).range := by
  refine le_antisymm (universallyLaurent_le gmModInversion Z2.pt) ?_
  rintro _ ⟨a, rfl⟩
  refine Subring.mem_iInf.mpr fun β => Subring.mem_iInf.mpr fun (f : Bool) => ?_
  cases f
  · exact ⟨a, rfl⟩
  · exact ⟨_, (latticeTorus.monomialPullback_algebraMap (AddEquiv.neg ℤ) a).symm⟩

/-- A space with `L(X) ≠ ℚ[Λ_α]`: in the two-chart `𝔾_m²` glued by `x ↦ x, y ↦ y(1 + x)`,
`y⁻¹` is a Laurent polynomial in the chart `false` but not universally Laurent, since
`y⁻¹(1 + x)⁻¹` is not a Laurent polynomial (evaluate `a(1 + x)y = 1` at `x = -1, y = 1`).
Catalogue: qt-con-prescheme-of-a-positive-space-and-its-ring-of-universally-la. -/
theorem universallyLaurent_rankTwo_ne_range :
    RankTwo.rankTwoSpace.universallyLaurent (Chaotic.of false) ≠
      (algebraMap (AddMonoidAlgebra ℚ (RankTwo.rankTwoSpace.ψ.obj (Chaotic.of false)).Λ)
        (torusScheme ℚ (RankTwo.rankTwoSpace.ψ.obj (Chaotic.of false)).Λ).functionField).range :=
    by
  intro h
  let yInv : 𝕃 2 := AddMonoidAlgebra.single (-Finsupp.single 1 1) 1
  have hy : yInv * 𝕩 (1 : Fin 2) = 1 := by
    rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, one_mul, ← AddMonoidAlgebra.one_def]
  have hm : algebraMap (𝕃 2) RankTwo.K2 yInv ∈
      RankTwo.rankTwoSpace.universallyLaurent (Chaotic.of false) := by
    rw [h]; exact ⟨yInv, rfl⟩
  obtain ⟨a, ha⟩ := Subring.mem_comap.mp (Subring.mem_iInf.mp (Subring.mem_iInf.mp hm
    (Chaotic.of true)) (Chaotic.hom (Chaotic.of true) (Chaotic.of false)))
  let a' : 𝕃 2 := a
  change algebraMap (𝕃 2) RankTwo.K2 a' = RankTwo.rankTwoPullback (algebraMap _ _ yInv) at ha
  have e : algebraMap (𝕃 2) RankTwo.K2 (a' * (𝕩 (1 : Fin 2) * RankTwo.u2)) =
      algebraMap (𝕃 2) RankTwo.K2 1 := by
    have hx1 : RankTwo.rankTwoPullback (algebraMap _ _ (𝕩 (1 : Fin 2))) =
        algebraMap (𝕃 2) RankTwo.K2 (𝕩 (1 : Fin 2)) * algebraMap _ _ RankTwo.u2 := by
      rw [RankTwo.rankTwoPullback_x1, RankTwo.u2, map_add, map_one]
    rw [map_mul, map_mul, ha, ← hx1, ← map_mul RankTwo.rankTwoPullback,
      ← map_mul (algebraMap (𝕃 2) RankTwo.K2), hy, map_one, map_one]
  have e' := congrArg RankTwo.evalNegOne (IsFractionRing.injective _ _ e)
  rw [map_mul, map_mul, RankTwo.evalNegOne_u2, mul_zero, mul_zero, map_one] at e'
  exact zero_ne_one e'

/-- Max-plus: the tropicalization of `ψ` sends `f + g` to the maximum of the tropical values.
Catalogue: qt-def-tropicalization. -/
theorem tropicalization_add {H₁ H₂ : PositiveTorus} (ψ : PositiveBirationalIso H₁ H₂) (A : Type)
    [AddCommGroup A] [LinearOrder A] [IsOrderedAddMonoid A] (l : H₁.Point (Tropical Aᵒᵈ))
    (f g h : H₂.positiveFunctions) (e : (h : (torusScheme ℚ H₂.Λ).functionField) = f + g) :
    OrderDual.ofDual (Tropical.untrop ((PositiveBirationalIso.tropicalization ψ A l).toFun h)) =
      max (OrderDual.ofDual
          (Tropical.untrop ((PositiveBirationalIso.tropicalization ψ A l).toFun f)))
        (OrderDual.ofDual
          (Tropical.untrop ((PositiveBirationalIso.tropicalization ψ A l).toFun g))) := by
  rw [(PositiveBirationalIso.tropicalization ψ A l).map_add' f g h e, Tropical.untrop_add]
  rfl

/-- A computed tropicalization: the inversion `x ↦ x⁻¹` of `𝔾_m` tropicalizes to `a ↦ −a` on the
coordinate `a = l(X^1)`.
Catalogue: qt-def-tropicalization. -/
theorem tropicalization_gmInversion (A : Type) [AddCommGroup A] [LinearOrder A]
    [IsOrderedAddMonoid A] (l : gm.Point (Tropical Aᵒᵈ)) :
    OrderDual.ofDual (Tropical.untrop
      ((Model.gmInversion.tropicalization A l).toFun (gm.character (1 : ℤ)))) =
      -OrderDual.ofDual (Tropical.untrop (l.toFun (gm.character (1 : ℤ)))) := by
  have hinv : (Model.gmInversion.tropicalization A l).toFun (gm.character (1 : ℤ)) =
      l.toFun (gm.character (-1 : ℤ)) := by
    change l.toFun ⟨latticeTorus.monomialPullback (AddEquiv.neg ℤ)
      (algebraMap (AddMonoidAlgebra ℚ ℤ) _ (AddMonoidAlgebra.single 1 1)), _⟩ = _
    congr 1
    refine Subtype.ext ?_
    change latticeTorus.monomialPullback (AddEquiv.neg ℤ)
      (algebraMap (AddMonoidAlgebra ℚ ℤ) _ (AddMonoidAlgebra.single 1 1)) =
        algebraMap (AddMonoidAlgebra ℚ ℤ) _ (AddMonoidAlgebra.single (-1) 1)
    rw [latticeTorus.monomialPullback_algebraMap, AddMonoidAlgebra.domCongr_single]
    rfl
  have hmul : ∀ v w : ℤ,
      (gm.character (v + w)).1 = (gm.character v).1 * (gm.character w).1 := fun v w => by
    change algebraMap (AddMonoidAlgebra ℚ ℤ) (torusScheme ℚ ℤ).functionField
      (AddMonoidAlgebra.single (v + w) 1) = algebraMap (AddMonoidAlgebra ℚ ℤ)
        (torusScheme ℚ ℤ).functionField (AddMonoidAlgebra.single v 1) *
      algebraMap (AddMonoidAlgebra ℚ ℤ) (torusScheme ℚ ℤ).functionField
        (AddMonoidAlgebra.single w 1)
    rw [← map_mul, AddMonoidAlgebra.single_mul_single, one_mul]
  have h0 : l.toFun (gm.character (0 : ℤ)) = 1 := by
    have := l.map_mul' _ _ _ (hmul 0 0)
    rw [add_zero] at this
    exact (mul_eq_left.mp this.symm)
  have h1 := l.map_mul' _ _ _ (hmul 1 (-1))
  rw [add_neg_cancel, h0] at h1
  rw [hinv, eq_neg_iff_add_eq_zero, add_comm]
  exact (congrArg (fun t : Tropical Aᵒᵈ => OrderDual.ofDual (Tropical.untrop t)) h1).symm

/-- A piecewise-linear computed case: the positive birational automorphism `x ↦ x, y ↦ y(1 + x)`
of `𝔾_m²` tropicalizes to `(a, b) ↦ (a, b + max 0 a)` in the coordinates `l(X^{e_j})`.
Catalogue: qt-def-tropicalization. -/
theorem tropicalization_rankTwo (A : Type) [AddCommGroup A] [LinearOrder A]
    [IsOrderedAddMonoid A] (l : (PositiveTorus.standard 2).Point (Tropical Aᵒᵈ)) :
    RankTwo.coord (RankTwo.rankTwoIso.tropicalization A l) (Finsupp.single 0 1) =
        RankTwo.coord l (Finsupp.single 0 1) ∧
      RankTwo.coord (RankTwo.rankTwoIso.tropicalization A l) (Finsupp.single 1 1) =
        RankTwo.coord l (Finsupp.single 1 1) + max 0 (RankTwo.coord l (Finsupp.single 0 1)) := by
  have one_mem : (1 : RankTwo.K2) ∈ latticeTorus.positiveRationalFunctions (Fin 2 →₀ ℤ) := by
    have h := ((PositiveTorus.standard 2).character 0).2
    rwa [show ((PositiveTorus.standard 2).character 0 : RankTwo.K2) = 1 by
      change algebraMap _ _ _ = _; rw [← AddMonoidAlgebra.one_def, map_one]] at h
  let one : (PositiveTorus.standard 2).positiveFunctions := ⟨1, one_mem⟩
  let c0 := (PositiveTorus.standard 2).character (Finsupp.single 0 1)
  let c1 := (PositiveTorus.standard 2).character (Finsupp.single 1 1)
  let g : (PositiveTorus.standard 2).positiveFunctions := ⟨_, RankTwo.one_add_x0_mem⟩
  have h1 : l.toFun one = 1 := mul_eq_left.mp (l.map_mul' one one one (mul_one _).symm).symm
  have hg : l.toFun g = 1 + l.toFun c0 := by rw [l.map_add' one c0 g rfl, h1]
  refine ⟨congrArg (fun t => OrderDual.ofDual (Tropical.untrop (l.toFun t)))
    (Subtype.ext RankTwo.rankTwoPullback_x0), ?_⟩
  have e : (RankTwo.rankTwoIso.tropicalization A l).toFun
      ((PositiveTorus.standard 2).character (Finsupp.single 1 1)) =
      l.toFun ((PositiveTorus.standard 2).character (Finsupp.single 1 1)) *
        (1 + l.toFun ((PositiveTorus.standard 2).character (Finsupp.single 0 1))) := by
    rw [← hg]; exact l.map_mul' c1 g _ RankTwo.rankTwoPullback_x1
  simp only [RankTwo.coord]
  rw [e]
  simp only [Tropical.untrop_mul, Tropical.untrop_add, Tropical.untrop_one]
  rfl

/-- Non-instance: the constant `-1` on `X(ℤ^t)` is not convex (`-1 ≰ -2` at the origin).
Catalogue: qt-def-convex-function. -/
theorem not_isConvex_const_neg_one :
    ¬ (PositiveSpace.tautological (Chaotic Unit) gm).IsConvex (Chaotic.of ()) ℤ
      (fun _ => (-1 : ℤ)) := by
  intro h
  have := h (Chaotic.of ()) (𝟙 _) (origin gm ℤ) (origin gm ℤ) (origin gm ℤ)
    (fun _ => (mul_one 1).symm)
  norm_num at this

/-- The constant `1` on `X(ℤ^t)` is convex (`1 ≤ 1 + 1`).
Catalogue: qt-def-convex-function. -/
theorem isConvex_const_one :
    (PositiveSpace.tautological (Chaotic Unit) gm).IsConvex (Chaotic.of ()) ℤ
      (fun _ => (1 : ℤ)) :=
  fun _ _ _ _ _ _ => by norm_num

/-- The chart hypothesis at work: on `X(ℤ^t)` of the one-chart `𝔾_m`, the coordinate function
`F(l) = l(X^1)` (read in `ℤ`) is convex, since `l₃(X^1) = l₁(X^1) ⊗ l₂(X^1)` gives
`F(l₃) = F(l₁) + F(l₂)`. Without the hypothesis it fails: `l₁ = l₂` the origin, `l₃` the point
with coordinate `+1`.
Catalogue: qt-def-convex-function. -/
theorem isConvex_coordinate :
    (PositiveSpace.tautological (Chaotic Unit) gm).IsConvex (Chaotic.of ()) ℤ
      (fun l => OrderDual.ofDual (Tropical.untrop (l.toFun (gm.character (1 : ℤ))))) := by
  intro _ _ l₁ l₂ l₃ h
  exact le_of_eq (congrArg (fun t : Tropical ℤᵒᵈ => OrderDual.ofDual (Tropical.untrop t))
    (h (1 : ℤ)))

/-- A linear function `F(l) = ⟨c, l⟩` (an additive map `L → ℤ`) is convex.
Catalogue: qt-def-convex-function. -/
theorem isSubadditive_of_addMonoidHom {L : Type} [AddCommGroup L] (F : L →+ ℤ) :
    Function.IsSubadditive F :=
  fun a b => (map_add F a b).le

/-- `|·|` on `ℤ` is convex (the triangle inequality), though not linear.
Catalogue: qt-def-convex-function. -/
theorem isSubadditive_abs : Function.IsSubadditive (fun l : ℤ => |l|) :=
  fun a b => abs_add_le a b

/-- Non-instance: `l ↦ l²` on `ℤ` is not convex (`(1 + 1)² = 4 > 2`).
Catalogue: qt-def-convex-function. -/
theorem not_isSubadditive_sq : ¬ Function.IsSubadditive (fun l : ℤ => l ^ 2) := by
  intro h
  have := h 1 1
  norm_num at this

/-- `1 ∈ ℝ_{>0}((ε))`.
Catalogue: qt-con-valuation-homomorphism-from-positive-laurent-series-to-the-t. -/
theorem one_mem_positiveLaurentSeries :
    (1 : HahnSeries ℤ ℝ) ∈ HahnSeries.positiveLaurentSeries := by
  show (0 : ℝ) < (1 : HahnSeries ℤ ℝ).leadingCoeff
  rw [HahnSeries.leadingCoeff_one]
  exact one_pos

/-- Non-instance: `-1 ∉ ℝ_{>0}((ε))` (its leading coefficient is negative).
Catalogue: qt-con-valuation-homomorphism-from-positive-laurent-series-to-the-t. -/
theorem neg_one_not_mem_positiveLaurentSeries :
    (-1 : HahnSeries ℤ ℝ) ∉ HahnSeries.positiveLaurentSeries := by
  show ¬ (0 : ℝ) < (-1 : HahnSeries ℤ ℝ).leadingCoeff
  rw [HahnSeries.leadingCoeff_neg, HahnSeries.leadingCoeff_one]
  norm_num

/-- `ε^k ∈ ℝ_{>0}((ε))`.
Catalogue: qt-con-valuation-homomorphism-from-positive-laurent-series-to-the-t. -/
theorem single_mem_positiveLaurentSeries (k : ℤ) :
    HahnSeries.single k (1 : ℝ) ∈ HahnSeries.positiveLaurentSeries := by
  show (0 : ℝ) < (HahnSeries.single k (1 : ℝ)).leadingCoeff
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.order_single one_ne_zero,
    HahnSeries.coeff_single_same]
  exact one_pos

/-- Agreement with Mathlib: `ℝ_{>0}((ε))` is the positive cone `{x | 0 < toLex x}` of the
lexicographic order on Laurent series (`HahnSeries.Lex`).
Catalogue: qt-con-valuation-homomorphism-from-positive-laurent-series-to-the-t. -/
theorem mem_positiveLaurentSeries_iff (x : HahnSeries ℤ ℝ) :
    x ∈ HahnSeries.positiveLaurentSeries ↔ 0 < toLex x :=
  HahnSeries.leadingCoeff_pos_iff (x := toLex x)

/-- `ℝ_{>0}((ε))` is closed under `+`. -/
theorem add_mem_positiveLaurentSeries {f g : HahnSeries ℤ ℝ}
    (hf : f ∈ HahnSeries.positiveLaurentSeries) (hg : g ∈ HahnSeries.positiveLaurentSeries) :
    f + g ∈ HahnSeries.positiveLaurentSeries :=
  (mem_positiveLaurentSeries_iff _).2
    (add_pos ((mem_positiveLaurentSeries_iff _).1 hf) ((mem_positiveLaurentSeries_iff _).1 hg))

/-- `ℝ_{>0}((ε))` is closed under `×`. -/
theorem mul_mem_positiveLaurentSeries {f g : HahnSeries ℤ ℝ}
    (hf : f ∈ HahnSeries.positiveLaurentSeries) (hg : g ∈ HahnSeries.positiveLaurentSeries) :
    f * g ∈ HahnSeries.positiveLaurentSeries :=
  (mem_positiveLaurentSeries_iff _).2
    (mul_pos ((mem_positiveLaurentSeries_iff _).1 hf) ((mem_positiveLaurentSeries_iff _).1 hg))

/-- `−deg` preserves `+`: `−deg(f + g) = max(−deg f, −deg g)`, the sum of `ℤ^t` (max-plus).
Catalogue: qt-con-valuation-homomorphism-from-positive-laurent-series-to-the-t. -/
theorem tropicalValuation_add (f g : HahnSeries.positiveLaurentSeries) :
    HahnSeries.tropicalValuation ⟨_, add_mem_positiveLaurentSeries f.2 g.2⟩ =
      HahnSeries.tropicalValuation f + HahnSeries.tropicalValuation g := by
  show Tropical.trop (OrderDual.toDual (-((f : HahnSeries ℤ ℝ) + g).order)) =
    Tropical.trop (OrderDual.toDual (-(f : HahnSeries ℤ ℝ).order)) +
      Tropical.trop (OrderDual.toDual (-(g : HahnSeries ℤ ℝ).order))
  rw [Model.order_add_of_leadingCoeff_pos f.2 g.2, ← Tropical.trop_min, ← max_neg_neg,
    toDual_max]

/-- `−deg` preserves `×`: `−deg(f g) = −deg f − deg g`, the product of `ℤ^t`.
Catalogue: qt-con-valuation-homomorphism-from-positive-laurent-series-to-the-t. -/
theorem tropicalValuation_mul (f g : HahnSeries.positiveLaurentSeries) :
    HahnSeries.tropicalValuation ⟨_, mul_mem_positiveLaurentSeries f.2 g.2⟩ =
      HahnSeries.tropicalValuation f * HahnSeries.tropicalValuation g := by
  show Tropical.trop (OrderDual.toDual (-((f : HahnSeries ℤ ℝ) * g).order)) =
    Tropical.trop (OrderDual.toDual (-(f : HahnSeries ℤ ℝ).order)) *
      Tropical.trop (OrderDual.toDual (-(g : HahnSeries ℤ ℝ).order))
  rw [HahnSeries.order_mul (HahnSeries.leadingCoeff_ne_zero.1 (ne_of_gt f.2))
    (HahnSeries.leadingCoeff_ne_zero.1 (ne_of_gt g.2)), ← Tropical.trop_add, neg_add]
  rfl

/-- `−deg(ε^k) = −k` in `ℤ^t`.
Catalogue: qt-con-valuation-homomorphism-from-positive-laurent-series-to-the-t. -/
theorem tropicalValuation_single (k : ℤ) :
    HahnSeries.tropicalValuation ⟨_, single_mem_positiveLaurentSeries k⟩ =
      Tropical.trop (OrderDual.toDual (-k)) := by
  show Tropical.trop (OrderDual.toDual (-(HahnSeries.single k (1 : ℝ)).order)) = _
  rw [HahnSeries.order_single one_ne_zero]

/-- `−deg(1) = 0`, the unit `1` of `ℤ^t`.
Catalogue: qt-con-valuation-homomorphism-from-positive-laurent-series-to-the-t. -/
theorem tropicalValuation_one :
    HahnSeries.tropicalValuation ⟨1, one_mem_positiveLaurentSeries⟩ = 1 := by
  show Tropical.trop (OrderDual.toDual (-(1 : HahnSeries ℤ ℝ).order)) = 1
  rw [HahnSeries.order_one, neg_zero]
  rfl

end PositiveSpaceSanity

namespace PositiveSpaceSanity

/-- The rank-one cluster `𝒳`-mutation `x ↦ x⁻¹` as a positive rational map `𝔾_m ⇢ 𝔾_m` of `Pos`:
its pullback `f(x) ↦ f(x⁻¹)` on positive functions (FG cluster ensembles, §1.1 and Definition 1.3).
Catalogue: qt-def-positive-space. -/
def gmInversionMap_prepWitness : PositiveMap gm gm :=
  PositiveTorus.Birational.toPos.map (X := gmB) (Y := gmB) Model.gmInversion

/-- The pullback of the mutation sends the coordinate `x = X^1` to `x⁻¹ = X^{-1}`.
Catalogue: qt-def-positive-space. -/
theorem gmInversionMap_prepWitness_character_one :
    gmInversionMap_prepWitness.pullback (gm.character (1 : ℤ)) = gm.character (-1 : ℤ) := by
  apply Subtype.ext
  change latticeTorus.monomialPullback (AddEquiv.neg ℤ)
    (algebraMap (AddMonoidAlgebra ℚ ℤ) _ (AddMonoidAlgebra.single 1 1)) =
      algebraMap (AddMonoidAlgebra ℚ ℤ) _ (AddMonoidAlgebra.single (-1) 1)
  rw [latticeTorus.monomialPullback_algebraMap, AddMonoidAlgebra.domCongr_single]
  rfl

/-- The mutation is not the identity of `𝔾_m` in `Pos`: it moves the coordinate `x`.
Catalogue: qt-def-positive-space. -/
theorem gmInversionMap_prepWitness_ne_id : gmInversionMap_prepWitness ≠ (𝟙 gm : gm ⟶ gm) := by
  intro h
  have e : (gm.character (-1 : ℤ)).1 = (gm.character (1 : ℤ)).1 := by
    rw [← gmInversionMap_prepWitness_character_one, h]
    rfl
  have e' : algebraMap (AddMonoidAlgebra ℚ ℤ) (torusScheme ℚ ℤ).functionField
      (AddMonoidAlgebra.single (-1) 1) =
        algebraMap (AddMonoidAlgebra ℚ ℤ) _ (AddMonoidAlgebra.single 1 1) := e
  have := (AddMonoidAlgebra.single_left_inj (R := ℚ) one_ne_zero).1
    (IsFractionRing.injective (AddMonoidAlgebra ℚ ℤ) _ e')
  omega

/-- Agreement of `AlgebraicGeometry.PositiveAtlas` with FG Definition 1.1: a positive atlas of
rank `n` on `X` exists iff there are a non-empty index set `C_X` and birational charts
`ψ_α : 𝔾_mⁿ ⇢ X` such that (ii) every transition `ψ_β⁻¹ ∘ ψ_α` is positive (the coordinates of
`ψ_β` are subtraction-free fractions in those of `ψ_α`) and (i) every `ψ_α` is regular off a
positive divisor (its domain contains the locus `g ≠ 0` of a non-zero positive Laurent polynomial).
Catalogue: qt-def-positive-atlas. -/
theorem positiveAtlas_agreement (X : Scheme.{0}) [IrreducibleSpace X] (n : ℕ) :
    Nonempty (PositiveAtlas X n) ↔
      ∃ (C : Type) (_ : Nonempty C) (ψ : C → (standardTorus n).PartialIso X),
        (∀ α β (j : Fin n), IsPositiveFraction (ψ α).coordinates ((ψ β).coordinates (𝕩 j))) ∧
        ∀ α, ∃ g : 𝕃 n, g ≠ 0 ∧ (∀ m, 0 ≤ g.coeff m) ∧
          (standardTorus n).basicOpen ((Scheme.ΓSpecIso _).inv.hom g) ≤
            (ψ α).toRationalMap.domain := by
  constructor
  · rintro ⟨A⟩
    exact ⟨A.Index, A.nonempty, A.chart, A.isPositiveFraction_coordinates,
      A.exists_positive_basicOpen_le_domain⟩
  · rintro ⟨C, hC, ψ, h1, h2⟩
    exact ⟨⟨C, hC, ψ, h1, h2⟩⟩

end PositiveSpaceSanity

noncomputable section

namespace PositiveSpaceTerms

open CategoryTheory AlgebraicGeometry PositiveSpaceSanity PositiveSpaceSanity.RankTwo

/-- The Laurent polynomial ring `ℚ[ℤ²]`. -/
local notation "𝕃₂" => AddMonoidAlgebra ℚ (Fin 2 →₀ ℤ)

/-- The coordinate `x_j`. -/
local notation "𝕪" j:max => AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ)

/-- The coordinate `X` (`j = 0`) or `Y` (`j = 1`) of `ℚ(X, Y)`. -/
abbrev xy (j : Fin 2) : K2 := algebraMap (𝕃₂) K2 (𝕪 j)

/-- Ring maps out of `ℚ(X, Y)` agreeing on `X` and `Y` agree. -/
theorem K2_ringHom_ext {f h : K2 →+* K2} (H : ∀ j, f (xy j) = h (xy j)) : f = h :=
  IsLocalization.ringHom_ext (nonZeroDivisors (𝕃₂)) (laurent_ringHom_ext H)

/-- The lattice automorphism `e₀ ↦ e₀ + e₁`, `e₁ ↦ -e₀` of `ℤ²`. -/
def a2Lattice : (Fin 2 →₀ ℤ) ≃+ (Fin 2 →₀ ℤ) where
  toFun v := Finsupp.single 0 (v 0 - v 1) + Finsupp.single 1 (v 0)
  invFun w := Finsupp.single 0 (w 1) + Finsupp.single 1 (w 1 - w 0)
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv w := by ext i; fin_cases i <;> simp
  map_add' v w := by ext i; fin_cases i <;> simp <;> ring

/-- The monomial map `X ↦ XY`, `Y ↦ X⁻¹` of `𝔾_m²`. -/
def a2Monomial : (std2B ⟶ std2B) := PositiveTorus.monomialIso a2Lattice

/-- The monomial map sends `X` to `XY`. -/
theorem a2Monomial_x0 : a2Monomial.pullback (xy 0) = xy 0 * xy 1 := by
  change latticeTorus.monomialPullback a2Lattice _ = _
  rw [latticeTorus.monomialPullback_algebraMap, AddMonoidAlgebra.domCongr_single, ← map_mul,
    AddMonoidAlgebra.single_mul_single, one_mul]
  congr 2
  ext i; fin_cases i <;> simp [a2Lattice]

/-- `X · X^{-e₀} = 1` in `ℚ(X, Y)`. -/
theorem xy0_mul_inv : xy 0 * algebraMap (𝕃₂) K2 (.single (Finsupp.single 0 (-1)) 1) = 1 := by
  rw [← map_mul, AddMonoidAlgebra.single_mul_single, one_mul, ← Finsupp.single_add,
    add_neg_cancel, Finsupp.single_zero, ← AddMonoidAlgebra.one_def, map_one]

/-- The monomial map sends `Y` to `X⁻¹`. -/
theorem a2Monomial_x1 : a2Monomial.pullback (xy 1) = (xy 0)⁻¹ := by
  change latticeTorus.monomialPullback a2Lattice _ = _
  have e : a2Lattice (Finsupp.single 1 1) = Finsupp.single 0 (-1) := by
    ext i; fin_cases i <;> simp [a2Lattice]
  rw [latticeTorus.monomialPullback_algebraMap, AddMonoidAlgebra.domCongr_single]
  erw [e]
  exact eq_inv_of_mul_eq_one_right xy0_mul_inv

/-- The generator of the cluster modular group `ℤ/5` of type `A₂` on the `𝒳`-space:
`(X, Y) ↦ (Y(1 + X⁻¹)⁻¹, X⁻¹)`, the inverse of `x ↦ x, y ↦ y(1 + x)` followed by a monomial map. -/
def a2Gen : (std2B ⟶ std2B) := Groupoid.inv (rankTwoIso : std2B ⟶ std2B) ≫ a2Monomial

/-- The pullback of the generator is the monomial pullback followed by the inverse of
`x ↦ x, y ↦ y(1 + x)`. -/
theorem a2Gen_pullback (f : K2) :
    a2Gen.pullback f = rankTwoPullback.symm (a2Monomial.pullback f) := rfl

/-- The inverse of `x ↦ x, y ↦ y(1 + x)` fixes `X`. -/
theorem rankTwoPullback_symm_x0 : rankTwoPullback.symm (xy 0) = xy 0 :=
  rankTwoPullback.symm_apply_eq.mpr rankTwoPullback_x0.symm

/-- The generator pulls `X` back to `XY(1 + X)⁻¹ = Y(1 + X⁻¹)⁻¹`. -/
theorem a2Gen_x0 : a2Gen.pullback (xy 0) = xy 0 * xy 1 * (1 + xy 0)⁻¹ := by
  rw [a2Gen_pullback, a2Monomial_x0, map_mul, rankTwoPullback_symm_x0]
  erw [rankTwoPullback_symm_x1]
  ring

/-- The generator pulls `Y` back to `X⁻¹`. -/
theorem a2Gen_x1 : a2Gen.pullback (xy 1) = (xy 0)⁻¹ := by
  rw [a2Gen_pullback, a2Monomial_x1, map_inv₀, rankTwoPullback_symm_x0]

/-- The pullback of the generator, as a ring automorphism of `ℚ(X, Y)`. -/
def Gr : K2 ≃+* K2 := a2Gen.pullback

/-- `Gr X = XY(1 + X)⁻¹`. -/
theorem Gr_x0 : Gr (xy 0) = xy 0 * xy 1 * (1 + xy 0)⁻¹ := a2Gen_x0

/-- `Gr Y = X⁻¹`. -/
theorem Gr_x1 : Gr (xy 1) = (xy 0)⁻¹ := a2Gen_x1

/-- The coordinates are non-zero. -/
theorem xy_ne_zero (j : Fin 2) : xy j ≠ 0 :=
  latticeTorus.ne_zero_of_mem_positiveRationalFunctions (algebraMap_x_mem j)

/-- `1 + Y ≠ 0` in `ℚ(X, Y)`. -/
theorem one_add_xy1_ne_zero : 1 + xy 1 ≠ 0 := by
  intro h
  have e : (𝕪 1 : 𝕃₂) = -1 := IsFractionRing.injective (𝕃₂) K2 (by
    rw [map_neg, map_one]; linear_combination h)
  have := congrArg (fun a : 𝕃₂ => a.coeff 0) e
  simp [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.one_def] at this

/-- `1 + X + XY ≠ 0` in `ℚ(X, Y)`. -/
theorem a2_key_ne_zero : 1 + xy 0 + xy 0 * xy 1 ≠ 0 := by
  have h : 1 + xy 0 + xy 0 * xy 1 = a2Gen.pullback (1 + xy 0) * (1 + xy 0) := by
    rw [show a2Gen.pullback (1 + xy 0) = Gr (1 + xy 0) from rfl, map_add, map_one, Gr_x0]
    field_simp [one_add_x0_ne_zero]
  rw [h]
  exact mul_ne_zero ((map_ne_zero _).2 one_add_x0_ne_zero) one_add_x0_ne_zero

section Pentagon

local notation "a" => xy 0
local notation "b" => xy 1
local notation "G" => Gr

/-- The generator sends `XY(1 + X)⁻¹` to `Y(1 + X + XY)⁻¹`. -/
theorem step1 : G (a * b * (1 + a)⁻¹) = b * (1 + a + a * b)⁻¹ := by
  have := xy_ne_zero 0; have := xy_ne_zero 1; have := one_add_x0_ne_zero
  have := a2_key_ne_zero
  simp only [map_mul, map_inv₀, map_add, map_one, Gr_x0, Gr_x1]
  field_simp

/-- The generator sends `Y(1 + X + XY)⁻¹` to `(X(1 + Y))⁻¹`. -/
theorem step2 : G (b * (1 + a + a * b)⁻¹) = (a * (1 + b))⁻¹ := by
  have := xy_ne_zero 0; have := xy_ne_zero 1; have h1a : 1 + a ≠ 0 := one_add_x0_ne_zero
  have h1b := one_add_xy1_ne_zero
  have : 1 + a + a * b + b ≠ 0 := by
    rw [show 1 + a + a * b + b = (1 + a) * (1 + b) by ring]; exact mul_ne_zero h1a h1b
  have := a2_key_ne_zero; have := one_add_xy1_ne_zero
  simp only [map_mul, map_inv₀, map_add, map_one, Gr_x0, Gr_x1]
  field_simp
  ring

/-- The generator sends `(X(1 + Y))⁻¹` to `Y⁻¹`. -/
theorem step3 : G ((a * (1 + b))⁻¹) = b⁻¹ := by
  have := xy_ne_zero 0; have := xy_ne_zero 1; have h1a : 1 + a ≠ 0 := one_add_x0_ne_zero
  have := a2_key_ne_zero; have := one_add_xy1_ne_zero
  simp only [map_mul, map_inv₀, map_add, map_one, Gr_x0, Gr_x1]
  field_simp
  rw [add_comm (xy 0) 1, div_self h1a]

/-- The generator sends `Y⁻¹` to `X`. -/
theorem step4 : G (b⁻¹) = a := by
  rw [map_inv₀, Gr_x1, inv_inv]

/-- The fifth power of the generator fixes `Y`. -/
theorem pent1 : G (G (G (G (G b)))) = b := by
  rw [Gr_x1]
  rw [map_inv₀ Gr (xy 0), Gr_x0]
  rw [map_inv₀ Gr, step1]
  rw [map_inv₀ Gr, step2]
  rw [map_inv₀ Gr, step3, inv_inv]

end Pentagon

/-- The pullback of a composite is the composite of the pullbacks. -/
theorem comp_pullback (ψ φ : std2B ⟶ std2B) (f : K2) :
    (ψ ≫ φ).pullback f = ψ.pullback (φ.pullback f) := rfl

/-- The pullback of the identity is the identity. -/
theorem id_pullback (f : K2) : (𝟙 std2B : std2B ⟶ std2B).pullback f = f := rfl

/-- The pentagon relation: the fifth power of the generator is the identity. -/
theorem a2Gen_pentagon : a2Gen ≫ a2Gen ≫ a2Gen ≫ a2Gen ≫ a2Gen = 𝟙 std2B := by
  refine PositiveBirationalIso.ext (RingEquiv.ext fun f => ?_)
  rw [comp_pullback, comp_pullback, comp_pullback, comp_pullback, id_pullback]
  have hG : ∀ x : K2, a2Gen.pullback x = Gr x := fun _ => rfl
  simp only [hG]
  have H := K2_ringHom_ext (f := ((((Gr.toRingHom.comp Gr.toRingHom).comp
    Gr.toRingHom).comp Gr.toRingHom).comp Gr.toRingHom))
    (h := RingHom.id K2) (Fin.forall_fin_two.mpr ⟨by
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
          RingHom.id_apply]
        rw [Gr_x0, step1, step2, step3, step4], by
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
          RingHom.id_apply]
        rw [Gr_x1, map_inv₀ Gr (xy 0), Gr_x0, map_inv₀ Gr, step1, map_inv₀ Gr, step2,
          map_inv₀ Gr, step3, inv_inv]⟩)
  have Hf := RingHom.congr_fun H f
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingHom.id_apply] at Hf
  rw [Hf]

/-- Separation: the generator sends `X` to no Laurent monomial `c X^w`. -/
theorem a2Gen_x0_ne_monomial (w : Fin 2 →₀ ℤ) (c : ℚ) :
    Gr (xy 0) ≠ algebraMap (𝕃₂) K2 (.single w c) := by
  intro h
  rw [Gr_x0] at h
  have e : (𝕪 0 * 𝕪 1 : 𝕃₂) = .single w c * u2 := IsFractionRing.injective (𝕃₂) K2 (by
    rw [map_mul, map_mul, ← h, u2, map_add, map_one, mul_assoc, inv_mul_cancel₀
      one_add_x0_ne_zero, mul_one])
  have := congrArg evalNegOne e
  rw [map_mul, map_mul, evalNegOne_u2, mul_zero] at this
  simp [evalNegOne, AddMonoidAlgebra.lift_single] at this

/-- The generator is not the identity. -/
theorem a2Gen_ne_id : a2Gen ≠ 𝟙 std2B := by
  intro h
  have e := congrArg (fun φ : std2B ⟶ std2B => φ.pullback (xy 0)) h
  exact a2Gen_x0_ne_monomial (Finsupp.single 0 1) 1 e

/-- The generator is not a monomial isomorphism. -/
theorem a2Gen_ne_monomialIso (e : (Fin 2 →₀ ℤ) ≃+ (Fin 2 →₀ ℤ)) :
    a2Gen ≠ PositiveTorus.monomialIso (H₁ := PositiveTorus.standard 2)
      (H₂ := PositiveTorus.standard 2) e := by
  intro h
  have h' := congrArg (fun φ : std2B ⟶ std2B => φ.pullback (xy 0)) h
  refine a2Gen_x0_ne_monomial (e (Finsupp.single 0 1)) 1 (h'.trans ?_)
  change latticeTorus.monomialPullback e _ = _
  rw [latticeTorus.monomialPullback_algebraMap, AddMonoidAlgebra.domCongr_single]

/-- The one-object groupoid with automorphism group `ℤ/5`. -/
def Z5 : Type := Unit

/-- The groupoid structure of `Z5`: composition is addition in `ZMod 5`. -/
local instance : Groupoid Z5 where
  Hom _ _ := ZMod 5
  id _ := 0
  comp a b := a + b
  id_comp := zero_add
  comp_id := add_zero
  assoc := add_assoc
  inv a := -a
  inv_comp := neg_add_cancel
  comp_inv := add_neg_cancel

/-- `Z5` is connected. -/
local instance : IsConnected Z5 :=
  IsConnected.of_induct (j₀ := ()) fun _ h0 _ _ => h0

/-- The object of `Z5`. -/
def Z5.pt : Z5 := ()

/-- A morphism of `Z5` as an element of `ZMod 5`. -/
def z5Val {a b : Z5} (k : a ⟶ b) : ZMod 5 := k

/-- The generator of `π₁(Z5) = ℤ/5`. -/
def z5Gen : Z5.pt ⟶ Z5.pt := (1 : ZMod 5)

/-- The generator as an automorphism of `𝔾_m²` in the groupoid of positive isomorphisms. -/
def a2Aut : Aut std2B := ⟨a2Gen, Groupoid.inv a2Gen, Groupoid.comp_inv _, Groupoid.inv_comp _⟩

/-- The generator has order dividing `5`. -/
theorem a2Aut_pow_five : a2Aut ^ 5 = 1 := by
  ext
  simp only [pow_succ, pow_zero, Aut.Aut_mul_def]
  change a2Gen ≫ a2Gen ≫ a2Gen ≫ a2Gen ≫ a2Gen ≫ 𝟙 std2B = 𝟙 std2B
  rw [Category.comp_id]
  exact a2Gen_pentagon

/-- Powers of the generator depend only on the exponent modulo `5`. -/
theorem a2Aut_pow_mod (n : ℕ) : a2Aut ^ n = a2Aut ^ (n % 5) := by
  conv_lhs => rw [← Nat.mod_add_div n 5, pow_add, pow_mul, a2Aut_pow_five, one_pow, mul_one]

/-- The functor `ℤ/5 ⥤ Pos`, `k ↦ g^k`, `g` the generator of the cluster modular group. -/
def a2Functor : Z5 ⥤ PositiveTorus.Birational where
  obj _ := std2B
  map {_ _} k := (a2Aut ^ (z5Val k).val).hom
  map_id _ := by
    change (a2Aut ^ (0 : ZMod 5).val).hom = 𝟙 _
    rw [ZMod.val_zero, pow_zero]
    rfl
  map_comp {_ _ _} k l := by
    change (a2Aut ^ (z5Val k + z5Val l).val).hom =
      (a2Aut ^ (z5Val k).val).hom ≫ (a2Aut ^ (z5Val l).val).hom
    rw [ZMod.val_add, ← a2Aut_pow_mod, add_comm, pow_add]
    rfl

/-- The cluster `𝒳`-space of type `A₂`: one seed torus `𝔾_m²`, coordinate groupoid with
fundamental group the cluster modular group `ℤ/5`, whose generator acts by
`(X, Y) ↦ (Y(1 + X⁻¹)⁻¹, X⁻¹)`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §4.4. -/
def a2XSpace : PositiveSpace.{0} where
  G := Z5
  ψ := a2Functor

/-- The generator of `π₁` acts by the generator `(X, Y) ↦ (Y(1 + X⁻¹)⁻¹, X⁻¹)`. -/
theorem a2XSpace_map_gen : a2XSpace.ψ.map z5Gen = a2Gen := by
  change (a2Aut ^ (1 : ZMod 5).val).hom = a2Gen
  rw [show (1 : ZMod 5).val = 1 from rfl, pow_one]
  rfl

/-- The generator is not the identity automorphism. -/
theorem a2Aut_ne_one : a2Aut ≠ 1 := fun h => a2Gen_ne_id (congrArg Iso.hom h)

/-- The fundamental group `ℤ/5` of `a2XSpace` acts faithfully on the seed torus. -/
theorem a2XSpace_faithful (k : Z5.pt ⟶ Z5.pt) (h : a2XSpace.ψ.map k = 𝟙 _) :
    k = 𝟙 Z5.pt := by
  have hk : a2Aut ^ (z5Val k).val = 1 := Iso.ext h
  have h5 := orderOf_dvd_of_pow_eq_one a2Aut_pow_five
  have hkd := orderOf_dvd_of_pow_eq_one hk
  by_contra hne
  have hk0 : z5Val k ≠ 0 := hne
  have hv : (z5Val k).val ≠ 0 := fun h0 => hk0 ((ZMod.val_eq_zero _).mp h0)
  have hg : Nat.gcd 5 (z5Val k).val = 1 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_five).2
    fun hd => hv (Nat.eq_zero_of_dvd_of_lt hd (ZMod.val_lt _))
  have h1 : orderOf a2Aut ∣ 1 := hg ▸ Nat.dvd_gcd h5 hkd
  exact a2Aut_ne_one (orderOf_eq_one_iff.mp (Nat.dvd_one.mp h1))

/-- First theorem (the source's statement at the term): the generator of `π₁ = ℤ/5` acts on
the seed torus by `X ↦ Y(1 + X⁻¹)⁻¹ = XY(1 + X)⁻¹`, `Y ↦ X⁻¹`, and its fifth power is the
identity. The last clause follows from functoriality; its content is that the functor exists,
which is the pentagon `a2Gen_pentagon`. -/
theorem a2XSpace_firstTheorem :
    (a2XSpace.ψ.map z5Gen).pullback (xy 0) = xy 0 * xy 1 * (1 + xy 0)⁻¹ ∧
      (a2XSpace.ψ.map z5Gen).pullback (xy 1) = (xy 0)⁻¹ ∧
      a2XSpace.ψ.map z5Gen ≫ a2XSpace.ψ.map z5Gen ≫ a2XSpace.ψ.map z5Gen ≫
        a2XSpace.ψ.map z5Gen ≫ a2XSpace.ψ.map z5Gen = 𝟙 _ := by
  rw [a2XSpace_map_gen]
  exact ⟨a2Gen_x0, a2Gen_x1, a2Gen_pentagon⟩

/-- Separation: the generator of `π₁` goes to a transition that is not a monomial map
(so `+` is used), and `π₁ = ℤ/5` acts faithfully; a tautological space, a monomial space or
a space with trivial `π₁` fails one of the clauses. -/
theorem a2XSpace_separation :
    (∀ e : (Fin 2 →₀ ℤ) ≃+ (Fin 2 →₀ ℤ), a2XSpace.ψ.map z5Gen ≠
      PositiveTorus.monomialIso (H₁ := PositiveTorus.standard 2)
        (H₂ := PositiveTorus.standard 2) e) ∧
      (∀ k : Z5.pt ⟶ Z5.pt, a2XSpace.ψ.map k = 𝟙 _ → k = 𝟙 Z5.pt) ∧
      z5Gen ≠ 𝟙 Z5.pt := by
  refine ⟨fun e => a2XSpace_map_gen ▸ a2Gen_ne_monomialIso e, a2XSpace_faithful, ?_⟩
  intro h
  exact absurd (congrArg ZMod.val (h : (1 : ZMod 5) = 0)) (by decide)

/-- An element of `ZMod 5` as a seed of `Chaotic (ZMod 5)`, and back. -/
def seedVal (i : Chaotic (ZMod 5)) : ZMod 5 := i

/-- The transition from seed `i` to seed `j` of the `A₂` exchange pentagon: `g^(j - i)`. -/
def a2SeedFunctor : Chaotic (ZMod 5) ⥤ PositiveTorus.Birational where
  obj _ := std2B
  map {i j} _ := (a2Aut ^ (seedVal j - seedVal i).val).hom
  map_id i := by
    rw [sub_self, ZMod.val_zero, pow_zero]
    rfl
  map_comp {i j k} _ _ := by
    rw [show seedVal k - seedVal i = (seedVal j - seedVal i) + (seedVal k - seedVal j) by ring,
      ZMod.val_add, ← a2Aut_pow_mod, add_comm, pow_add]
    rfl

/-- The cluster `𝒳`-variety of type `A₂` as a positive atlas: the five seed tori of the
exchange pentagon, seed `i` glued to seed `i + 1` by the mutation followed by the swap
`(X, Y) ↦ (Y(1 + X⁻¹)⁻¹, X⁻¹)`; coordinate groupoid the five seeds, trivial fundamental group.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §4.4. -/
def a2XSeedAtlas : PositiveSpace.{0} where
  G := Chaotic (ZMod 5)
  ψ := a2SeedFunctor

/-- The transition from seed `i` to seed `j = i + 1` of the exchange pentagon is the generator. -/
theorem a2XSeedAtlas_map_of_eq_add_one (i j : ZMod 5) (h : j = i + 1) :
    a2XSeedAtlas.ψ.map (Chaotic.hom (Chaotic.of i) (Chaotic.of j)) = a2Gen := by
  subst h
  change (a2Aut ^ ((i + 1) - i).val).hom = a2Gen
  rw [add_sub_cancel_left, show (1 : ZMod 5).val = 1 from rfl, pow_one]
  rfl

/-- First theorem at the five-seed atlas: for every `i`, the transition from seed `i` to seed
`i + 1` is the generator `X ↦ XY(1 + X)⁻¹`, `Y ↦ X⁻¹` (the mutation followed by the swap), and the
five transitions `0 → 1 → 2 → 3 → 4 → 0` around the exchange pentagon compose to the identity. The
last clause follows from functoriality; its content is `a2Gen_pentagon`. -/
theorem a2XSeedAtlas_firstTheorem :
    (∀ i : ZMod 5,
      a2XSeedAtlas.ψ.map (Chaotic.hom (Chaotic.of i) (Chaotic.of (i + 1))) = a2Gen) ∧
      a2XSeedAtlas.ψ.map (Chaotic.hom (Chaotic.of (0 : ZMod 5)) (Chaotic.of 1)) ≫
        a2XSeedAtlas.ψ.map (Chaotic.hom (Chaotic.of (1 : ZMod 5)) (Chaotic.of 2)) ≫
        a2XSeedAtlas.ψ.map (Chaotic.hom (Chaotic.of (2 : ZMod 5)) (Chaotic.of 3)) ≫
        a2XSeedAtlas.ψ.map (Chaotic.hom (Chaotic.of (3 : ZMod 5)) (Chaotic.of 4)) ≫
        a2XSeedAtlas.ψ.map (Chaotic.hom (Chaotic.of (4 : ZMod 5)) (Chaotic.of 0)) = 𝟙 std2B := by
  refine ⟨fun i => a2XSeedAtlas_map_of_eq_add_one i _ rfl, ?_⟩
  rw [a2XSeedAtlas_map_of_eq_add_one 0 1 (by decide),
    a2XSeedAtlas_map_of_eq_add_one 1 2 (by decide), a2XSeedAtlas_map_of_eq_add_one 2 3 (by decide),
    a2XSeedAtlas_map_of_eq_add_one 3 4 (by decide), a2XSeedAtlas_map_of_eq_add_one 4 0 (by decide)]
  exact a2Gen_pentagon

/-- Separation at the five-seed atlas: the transition between neighbouring seeds is not a
monomial map. -/
theorem a2XSeedAtlas_separation (e : (Fin 2 →₀ ℤ) ≃+ (Fin 2 →₀ ℤ)) :
    a2XSeedAtlas.ψ.map (Chaotic.hom (Chaotic.of (0 : ZMod 5)) (Chaotic.of 1)) ≠
      PositiveTorus.monomialIso (H₁ := PositiveTorus.standard 2)
        (H₂ := PositiveTorus.standard 2) e :=
  a2XSeedAtlas_map_of_eq_add_one 0 1 (by decide) ▸ a2Gen_ne_monomialIso e

/-- Check (a general fact about any positive space, evaluated at `𝔾_m / (ℤ/2)`): the chart map
`H_α(ℤ^t) → X(ℤ^t)` along the loop is a bijection. -/
theorem gmModInversion_ofChart_bijective :
    Function.Bijective (gmModInversion.ofChart (P := Tropical ℤᵒᵈ) z2Loop) :=
  ofChart_bijective_gmModInversion

/-- Separation: the fundamental group `ℤ/2` of `𝔾_m / (ℤ/2)` acts non-trivially on
`X(ℤ^t)`, whereas every loop of a tautological space (one torus, identity transitions) acts
trivially. -/
theorem gmModInversion_separation :
    (PositiveSpace.tautological Z2 gm).ψ.map z2Loop = 𝟙 _ ∧
      gmModInversion.ψ.map z2Loop ≠ 𝟙 _ ∧
      ∃ (γ : @Aut gmModInversion.G _ Z2.pt)
        (l : gmModInversion.points Z2.pt (Tropical ℤᵒᵈ)),
        gmModInversion.fundamentalGroupAction Z2.pt _ γ l ≠ l :=
  ⟨rfl, gmModInversion_map_loop_ne_id, exists_smul_ne_gmModInversion⟩

/-- The coordinate groupoid of `𝔾_m / (ℤ/2)` is not a set: its loop is not the identity. -/
theorem gmModInversion_loop_ne_id :
    (z2Loop : Z2.pt ⟶ Z2.pt) ≠ 𝟙 Z2.pt :=
  fun h => Bool.noConfusion (h : (true : Bool) = false)

/-- Check: the ring of universally Laurent polynomials of `𝔾_m / (ℤ/2)` is `ℚ[x^{±1}]`. -/
theorem gmModInversion_universallyLaurent :
    gmModInversion.universallyLaurent Z2.pt =
      (algebraMap (AddMonoidAlgebra ℚ ℤ) (torusScheme ℚ ℤ).functionField).range :=
  universallyLaurent_gmModInversion

/-- The positive rationals `ℚ_{>0}`. -/
abbrev PosRat : Type := {x : ℚ // 0 < x}

/-- `(ℚ_{>0}, +, ·)` is a semifield. -/
@[instance_reducible] def posRatSemifield : ClusterAlgebra.CoefficientSemifield PosRat :=
  { (inferInstance : CommGroup PosRat), (inferInstance : AddCommSemigroup PosRat) with
    add_mul := fun a b c =>
      Subtype.ext (show ((a : ℚ) + b) * c = (a : ℚ) * c + (b : ℚ) * c from _root_.add_mul _ _ _) }

attribute [local instance] posRatSemifield

/-- Evaluation of Laurent polynomials at `X = Y = 1`. -/
def evOne : 𝕃₂ →+* ℚ :=
  (AddMonoidAlgebra.lift ℚ ℚ (Fin 2 →₀ ℤ) (1 : Multiplicative (Fin 2 →₀ ℤ) →* ℚ)).toRingHom

/-- `c X^v` evaluates to `c` at `X = Y = 1`. -/
theorem evOne_single (v : Fin 2 →₀ ℤ) (r : ℚ) : evOne (.single v r) = r := by
  simp [evOne, AddMonoidAlgebra.lift_single]

/-- A non-zero Laurent polynomial with non-negative coefficients is positive at `X = Y = 1`. -/
theorem evOne_pos {a : 𝕃₂} (ha : a ≠ 0) (ha' : ∀ v, 0 ≤ a.coeff v) : 0 < evOne a := by
  classical
  suffices H : ∀ a : 𝕃₂, (∀ v, 0 ≤ a.coeff v) → a = 0 ∨ 0 < evOne a from (H a ha').resolve_left ha
  intro a
  induction a using AddMonoidAlgebra.induction with
  | zero => exact fun _ => .inl rfl
  | single_add m r x hm hr ih =>
    intro hpos
    have hxm : x.coeff m = 0 := Finsupp.notMem_support_iff.mp hm
    have hr' : 0 < r := by
      have := hpos m
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_same, hxm, add_zero] at this
      exact lt_of_le_of_ne this (Ne.symm hr)
    have hx : ∀ v, 0 ≤ x.coeff v := fun v => by
      by_cases hv : v = m
      · rw [hv, hxm]
      · have := hpos v
        rwa [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
          Finsupp.single_eq_of_ne hv, zero_add] at this
    right
    rw [map_add, evOne_single]
    rcases ih hx with rfl | h
    · rwa [map_zero, add_zero]
    · exact add_pos hr' h

/-- The value at `X = Y = 1` of a positive function `f = a / b`. -/
def valOne (f : K2) (hf : f ∈ latticeTorus.positiveRationalFunctions (Fin 2 →₀ ℤ)) : ℚ :=
  evOne hf.choose / evOne hf.choose_spec.choose

/-- The value at `X = Y = 1` of `f = a / b` is `a(1, 1) / b(1, 1)`, for any such `a, b`. -/
theorem valOne_eq (f : K2) (hf : f ∈ latticeTorus.positiveRationalFunctions (Fin 2 →₀ ℤ))
    (a b : 𝕃₂) (hb : evOne b ≠ 0) (h : f * algebraMap _ K2 b = algebraMap _ K2 a) :
    valOne f hf = evOne a / evOne b := by
  obtain ⟨-, hb', -, hb'', h'⟩ := hf.choose_spec.choose_spec
  have hpos := evOne_pos hb' hb''
  have e : hf.choose * b = a * hf.choose_spec.choose := IsFractionRing.injective (𝕃₂) K2 (by
    rw [map_mul, map_mul]
    linear_combination (-(algebraMap (𝕃₂) K2 b)) * h' +
      (algebraMap (𝕃₂) K2 hf.choose_spec.choose) * h)
  have e' := congrArg evOne e
  rw [map_mul, map_mul] at e'
  rw [valOne, div_eq_div_iff hpos.ne' hb]
  linear_combination e'

/-- The value of a positive function at `X = Y = 1` is positive. -/
theorem valOne_pos (f : K2) (hf : f ∈ latticeTorus.positiveRationalFunctions (Fin 2 →₀ ℤ)) :
    0 < valOne f hf := by
  obtain ⟨ha, hb, ha', hb', -⟩ := hf.choose_spec.choose_spec
  exact div_pos (evOne_pos ha ha') (evOne_pos hb hb')

/-- The point `X = Y = 1` of `𝔾_m²(ℚ_{>0})`: a positive function `a / b` goes to
`a(1, 1) / b(1, 1)`. -/
def pointOne : (PositiveTorus.standard 2).Point PosRat where
  toFun f := ⟨valOne f.1 f.2, valOne_pos f.1 f.2⟩
  map_add' f g h e := by
    obtain ⟨a₁, b₁, -, hb₁, -, hb₁', h₁⟩ := f.2
    obtain ⟨a₂, b₂, -, hb₂, -, hb₂', h₂⟩ := g.2
    have p₁ := evOne_pos hb₁ hb₁'
    have p₂ := evOne_pos hb₂ hb₂'
    apply Subtype.ext
    change valOne h.1 h.2 = valOne f.1 f.2 + valOne g.1 g.2
    rw [valOne_eq f.1 f.2 a₁ b₁ p₁.ne' h₁, valOne_eq g.1 g.2 a₂ b₂ p₂.ne' h₂,
      valOne_eq h.1 h.2 (a₁ * b₂ + a₂ * b₁) (b₁ * b₂) (by rw [map_mul]; positivity) (by
        rw [e, map_mul, map_add, map_mul, map_mul, ← h₁, ← h₂]; ring)]
    rw [map_add, map_mul, map_mul, map_mul]
    field_simp
  map_mul' f g h e := by
    obtain ⟨a₁, b₁, -, hb₁, -, hb₁', h₁⟩ := f.2
    obtain ⟨a₂, b₂, -, hb₂, -, hb₂', h₂⟩ := g.2
    have p₁ := evOne_pos hb₁ hb₁'
    have p₂ := evOne_pos hb₂ hb₂'
    apply Subtype.ext
    change valOne h.1 h.2 = valOne f.1 f.2 * valOne g.1 g.2
    rw [valOne_eq f.1 f.2 a₁ b₁ p₁.ne' h₁, valOne_eq g.1 g.2 a₂ b₂ p₂.ne' h₂,
      valOne_eq h.1 h.2 (a₁ * a₂) (b₁ * b₂) (by rw [map_mul]; positivity) (by
        rw [e, map_mul, map_mul, ← h₁, ← h₂]; ring)]
    rw [map_mul, map_mul]
    field_simp

/-- The generator of the cluster modular group moves the point `X = Y = 1`: `X` becomes `1/2`. -/
theorem a2Gen_moves_pointOne : PositiveTorus.Point.map a2Gen pointOne ≠ pointOne := by
  intro h
  have hX := congrArg (fun l : (PositiveTorus.standard 2).Point PosRat =>
    ((l.toFun ((PositiveTorus.standard 2).character (Finsupp.single 0 1)) : PosRat) : ℚ)) h
  have h0 : evOne (𝕪 0) = 1 := evOne_single _ _
  have h1 : evOne (𝕪 1) = 1 := evOne_single _ _
  have hc : (((PositiveTorus.standard 2).character (Finsupp.single 0 1)) : K2) = xy 0 := rfl
  change valOne (a2Gen.pullback ((PositiveTorus.standard 2).character (Finsupp.single 0 1)).1) _ =
    valOne ((PositiveTorus.standard 2).character (Finsupp.single 0 1)).1 _ at hX
  rw [valOne_eq ((PositiveTorus.standard 2).character (Finsupp.single 0 1)).1 _ (𝕪 0) 1
      (by rw [map_one]; norm_num) (by rw [hc, map_one, mul_one]),
    valOne_eq (a2Gen.pullback ((PositiveTorus.standard 2).character (Finsupp.single 0 1)).1) _
      (𝕪 0 * 𝕪 1) u2 (by rw [u2, map_add, map_one, h0]; norm_num) (by
        rw [hc]
        change Gr (xy 0) * _ = _
        rw [Gr_x0, u2, map_add, map_one, map_mul, mul_assoc, inv_mul_cancel₀
          one_add_x0_ne_zero, mul_one])] at hX
  rw [map_mul, h0, h1, u2, map_add, map_one, h0] at hX
  norm_num at hX

/-- The generator of `π₁(Z5) = ℤ/5` as an automorphism. -/
def z5GenAut : Aut Z5.pt := ⟨z5Gen, (-1 : ZMod 5), add_neg_cancel (1 : ZMod 5),
  neg_add_cancel (1 : ZMod 5)⟩

/-- The source's statement that `π₁` acts on `X(P)`, non-trivially at `a2XSpace`: the generator
of `ℤ/5` moves the point `X = Y = 1` of `X(ℚ_{>0})`. -/
theorem a2XSpace_action_ne :
    a2XSpace.fundamentalGroupAction Z5.pt PosRat z5GenAut pointOne ≠ pointOne := by
  change PositiveTorus.Point.map (a2XSpace.ψ.map z5Gen) pointOne ≠ pointOne
  rw [a2XSpace_map_gen]
  exact a2Gen_moves_pointOne

end PositiveSpaceTerms

namespace PositiveSpaceSanity

open Polynomial

namespace Shift

/-- The torus `𝔾_m` (lattice `ℤ`). -/
abbrev H1 : PositiveTorus := { Λ := ℤ }

/-- Its function field `ℚ(x)`. -/
abbrev K1 : Type := (torusScheme ℚ ℤ).functionField

/-- `ℚ[x] → ℚ[x^{±1}] → ℚ(x)`. -/
instance algebraPolynomial : Algebra ℚ[X] K1 :=
  ((algebraMap (LaurentPolynomial ℚ) K1).comp Polynomial.toLaurent).toAlgebra

theorem algebraMap_polynomial (p : ℚ[X]) :
    algebraMap ℚ[X] K1 p = algebraMap (LaurentPolynomial ℚ) K1 (Polynomial.toLaurent p) := rfl

instance faithfulSMul_polynomial : FaithfulSMul ℚ[X] K1 :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr
    ((IsFractionRing.injective (LaurentPolynomial ℚ) K1).comp Polynomial.toLaurent_injective)

/-- `ℚ(x)` is also the fraction field of `ℚ[x]`. -/
instance isFractionRing_polynomial : IsFractionRing ℚ[X] K1 := by
  refine IsFractionRing.of_field _ _ fun z => ?_
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := LaurentPolynomial ℚ) z
  obtain ⟨n, a', ha⟩ := LaurentPolynomial.exists_T_pow a
  obtain ⟨m, b', hb'⟩ := LaurentPolynomial.exists_T_pow b
  refine ⟨a' * X ^ m, b' * X ^ n, ?_⟩
  have hc : algebraMap (LaurentPolynomial ℚ) K1 (LaurentPolynomial.T n * LaurentPolynomial.T m)
      ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
    ((LaurentPolynomial.isUnit_T n).mul (LaurentPolynomial.isUnit_T m)).ne_zero
  simp only [PositiveSpaceSanity.Shift.algebraMap_polynomial, map_mul,
    Polynomial.toLaurent_X_pow]
  rw [ha, hb', ← mul_div_mul_right _ _ hc]
  simp only [map_mul]
  ring

/-- The pullback `x ↦ x + 1` of `ℚ(x)` (Taylor shift). -/
def shiftPullback : K1 ≃+* K1 :=
  IsFractionRing.ringEquivOfRingEquiv (A := ℚ[X]) (B := ℚ[X]) (taylorEquiv (1 : ℚ)).toRingEquiv

theorem shiftPullback_algebraMap (p : ℚ[X]) :
    PositiveSpaceSanity.Shift.shiftPullback (algebraMap ℚ[X] K1 p) =
      algebraMap ℚ[X] K1 (taylor 1 p) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ p

theorem x_eq : algebraMap (AddMonoidAlgebra ℚ ℤ) K1 (AddMonoidAlgebra.single 1 1) =
    algebraMap ℚ[X] K1 X := by
  rw [PositiveSpaceSanity.Shift.algebraMap_polynomial, Polynomial.toLaurent_X]; rfl

theorem shiftPullback_x : PositiveSpaceSanity.Shift.shiftPullback
    (algebraMap (AddMonoidAlgebra ℚ ℤ) K1 (AddMonoidAlgebra.single 1 1)) =
      algebraMap (AddMonoidAlgebra ℚ ℤ) K1 (AddMonoidAlgebra.single 1 1) + 1 := by
  rw [PositiveSpaceSanity.Shift.x_eq, PositiveSpaceSanity.Shift.shiftPullback_algebraMap, taylor_X,
    map_add, C_1, map_one]

/-- `x + 1` is a positive function. -/
theorem x_add_one_mem : algebraMap (AddMonoidAlgebra ℚ ℤ) K1 (AddMonoidAlgebra.single 1 1) + 1 ∈
    H1.positiveFunctions := by
  classical
  rw [← map_one (algebraMap (AddMonoidAlgebra ℚ ℤ) K1), ← map_add]
  refine latticeTorus.map_mem_positiveRationalFunctions _ (fun v => (H1.character v).2) ?_
    fun v => ?_
  · intro h
    have h1 : (AddMonoidAlgebra.single (1 : ℤ) (1 : ℚ) + 1).coeff 1 =
        (0 : AddMonoidAlgebra ℚ ℤ).coeff 1 := by rw [h]
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.one_def,
      AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      Finsupp.single_apply, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
    norm_num at h1
  · simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
      Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> norm_num

/-- The shift sends every character `x^v` to the positive function `(x + 1)^v`. -/
theorem shiftPullback_single_mem (v : ℤ) :
    PositiveSpaceSanity.Shift.shiftPullback
      (algebraMap (AddMonoidAlgebra ℚ ℤ) K1 (AddMonoidAlgebra.single v 1)) ∈
      H1.positiveFunctions := by
  have hT : ∀ w : ℤ, (AddMonoidAlgebra.single w 1 : AddMonoidAlgebra ℚ ℤ) =
      LaurentPolynomial.T w := fun _ => rfl
  have h1 := PositiveSpaceSanity.Shift.shiftPullback_x
  rw [hT] at h1
  have hm1 : PositiveSpaceSanity.Shift.shiftPullback
      (algebraMap (AddMonoidAlgebra ℚ ℤ) K1 (LaurentPolynomial.T (-1))) =
      (PositiveSpaceSanity.Shift.shiftPullback
        (algebraMap (AddMonoidAlgebra ℚ ℤ) K1 (LaurentPolynomial.T 1)))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, ← map_mul, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero,
      map_one, map_one]
  rw [hT]
  induction v using Int.induction_on with
  | zero =>
    rw [LaurentPolynomial.T_zero, map_one, map_one]
    refine ⟨1, 1, one_ne_zero, one_ne_zero, fun w => ?_, fun w => ?_, by rw [map_one, mul_one]⟩ <;>
    · rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs <;> norm_num
  | succ i ih =>
    rw [LaurentPolynomial.T_add, map_mul, map_mul, h1]
    exact latticeTorus.mul_mem_positiveRationalFunctions ih
      PositiveSpaceSanity.Shift.x_add_one_mem
  | pred i ih =>
    rw [sub_eq_add_neg, LaurentPolynomial.T_add, map_mul, map_mul, hm1, h1]
    exact latticeTorus.mul_mem_positiveRationalFunctions ih
      (latticeTorus.inv_mem_positiveRationalFunctions PositiveSpaceSanity.Shift.x_add_one_mem)

/-- The shift `x ↦ x + 1` is a positive rational map. -/
theorem mapsTo_shiftPullback :
    Set.MapsTo PositiveSpaceSanity.Shift.shiftPullback H1.positiveFunctions
      H1.positiveFunctions := by
  rintro f ⟨a, b, ha, hb, ha', hb', h⟩
  let φ := PositiveSpaceSanity.Shift.shiftPullback.toRingHom.comp
    (algebraMap (AddMonoidAlgebra ℚ ℤ) K1)
  have hφ : ∀ v, φ (.single v 1) ∈ latticeTorus.positiveRationalFunctions ℤ :=
    PositiveSpaceSanity.Shift.shiftPullback_single_mem
  have hφb := latticeTorus.map_mem_positiveRationalFunctions φ hφ hb hb'
  have e : PositiveSpaceSanity.Shift.shiftPullback f * φ b = φ a := by
    simp only [φ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      ← map_mul, h]
  rw [eq_div_of_mul_eq (latticeTorus.ne_zero_of_mem_positiveRationalFunctions hφb) e,
    div_eq_mul_inv]
  exact latticeTorus.mul_mem_positiveRationalFunctions
    (latticeTorus.map_mem_positiveRationalFunctions φ hφ ha ha')
    (latticeTorus.inv_mem_positiveRationalFunctions hφb)

/-- A rank-one analogue of FG's `x′ = x + y`, `y′ = y`, on `𝔾_m`: the positive map `x′ = x + 1`
(the inverse `x = x′ − 1` vanishes at `x′ = 1`). -/
def shiftMap : PositiveMap H1 H1 where
  pullback f := ⟨PositiveSpaceSanity.Shift.shiftPullback f,
    PositiveSpaceSanity.Shift.mapsTo_shiftPullback f.2⟩
  map_add' _ _ _ e := by simp only [e, map_add]
  map_mul' _ _ _ e := by simp only [e, map_mul]

end Shift

/-- There is a positive map of `𝔾_m` that pulls `x` back to `x + 1`, although the inverse
substitution sends the positive function `x` to `x − 1`, which is not positive.
Catalogue: qt-def-positive-space. -/
theorem exists_positiveMap_add_one :
    ∃ φ : PositiveMap ({ Λ := ℤ } : PositiveTorus) { Λ := ℤ },
      (φ.pullback (PositiveTorus.character { Λ := ℤ } 1) : (torusScheme ℚ ℤ).functionField) =
      algebraMap (AddMonoidAlgebra ℚ ℤ) (torusScheme ℚ ℤ).functionField
        (AddMonoidAlgebra.single 1 1) + 1 :=
  ⟨Shift.shiftMap, PositiveSpaceSanity.Shift.shiftPullback_x⟩

/-- Monomial maps compose contravariantly: first `i_e`, then `i_f` is `i_{e ∘ f}`. -/
theorem monomialIso_comp {H : PositiveTorus} (e f : H.Λ ≃+ H.Λ) :
    ((show @Quiver.Hom PositiveTorus.Birational _ H H from PositiveTorus.monomialIso e) ≫
      (show @Quiver.Hom PositiveTorus.Birational _ H H from PositiveTorus.monomialIso f)) =
    (show @Quiver.Hom PositiveTorus.Birational _ H H from
      PositiveTorus.monomialIso (f.trans e)) := by
  refine PositiveBirationalIso.ext ?_
  change (latticeTorus.monomialPullback f).trans (latticeTorus.monomialPullback e) =
    latticeTorus.monomialPullback (f.trans e)
  have h : (AddMonoidAlgebra.domCongr ℚ ℚ f).toRingEquiv.trans
      (AddMonoidAlgebra.domCongr ℚ ℚ e).toRingEquiv =
      (AddMonoidAlgebra.domCongr ℚ ℚ (f.trans e)).toRingEquiv := by
    refine RingEquiv.ext fun x => ?_
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single v q => simp [AddMonoidAlgebra.domCongr_single]
  rw [latticeTorus.monomialPullback, latticeTorus.monomialPullback,
    ← IsFractionRing.ringEquivOfRingEquiv_comp, h]
  rfl

/-- Recovery: `ψ_*` of an isomorphism of `Pos` is `ψ_*` of the positive map `toPos ψ`.
Catalogue: qt-def-p-points-x-p-of-a-positive-space. -/
theorem point_map_eq_mapPos {P : Type} [ClusterAlgebra.CoefficientSemifield P]
    {H₁ H₂ : PositiveTorus} (ψ : PositiveBirationalIso H₁ H₂) (l : H₁.Point P) :
    PositiveTorus.Point.map ψ l =
      PositiveTorus.Point.mapPos (PositiveTorus.Birational.toPos.map
        (X := (H₁ : PositiveTorus.Birational)) (Y := (H₂ : PositiveTorus.Birational)) ψ) l :=
  rfl

/-- Recovery: the tropicalization of an isomorphism of `Pos` is that of the positive map `toPos ψ`.
Catalogue: qt-def-tropicalization. -/
theorem tropicalization_eq_tropicalMap {H₁ H₂ : PositiveTorus} (ψ : PositiveBirationalIso H₁ H₂)
    (A : Type) [AddCommGroup A] [LinearOrder A] [IsOrderedAddMonoid A]
    (l : H₁.Point (Tropical Aᵒᵈ)) :
    ψ.tropicalization A l =
      PositiveMap.tropicalMap (PositiveTorus.Birational.toPos.map
        (X := (H₁ : PositiveTorus.Birational)) (Y := (H₂ : PositiveTorus.Birational)) ψ) A l :=
  rfl

/-- The constant `1/2` is not universally Laurent over `ℤ`: in every tautological space on `𝔾_m` it
is not in the image of `ℤ[x^{±1}]` (FG, p. 3: the ring of regular functions on `𝔾_m` is
`ℤ[X, X⁻¹]`).
Catalogue: qt-con-prescheme-of-a-positive-space-and-its-ring-of-universally-la. -/
theorem half_not_mem_universallyLaurentInt :
    ∀ (G : Type) [Groupoid.{0} G] [IsConnected G] (α : G),
      algebraMap (AddMonoidAlgebra ℚ ℤ) (torusScheme ℚ ℤ).functionField
          (AddMonoidAlgebra.single 0 (1 / 2 : ℚ)) ∉
        (PositiveSpace.tautological G { Λ := ℤ }).universallyLaurentInt α := by
  intro G _ _ α h
  obtain ⟨p, hp⟩ := Subring.mem_comap.mp (Subring.mem_iInf.mp (Subring.mem_iInf.mp h α) (𝟙 α))
  let p' : AddMonoidAlgebra ℤ ℤ := p
  change algebraMap (AddMonoidAlgebra ℚ ℤ) (torusScheme ℚ ℤ).functionField
    (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) p') = algebraMap _ _ _ at hp
  have e := congrArg (fun q : AddMonoidAlgebra ℚ ℤ => q.coeff 0)
    (IsFractionRing.injective (AddMonoidAlgebra ℚ ℤ) (torusScheme ℚ ℤ).functionField hp)
  simp only [AddMonoidAlgebra.coeff_mapRingHom, eq_intCast, AddMonoidAlgebra.coeff_single,
    Finsupp.single_eq_same] at e
  have e2 : ((2 * p'.coeff 0 : ℤ) : ℚ) = 1 := by push_cast; rw [e]; norm_num
  have e3 : 2 * p'.coeff 0 = 1 := by exact_mod_cast e2
  omega

/-- The integral `L(X)` lies in its `ℚ`-form.
Catalogue: qt-con-prescheme-of-a-positive-space-and-its-ring-of-universally-la. -/
theorem universallyLaurentInt_le_universallyLaurent (X : PositiveSpace.{0}) (α : X.G) :
    X.universallyLaurentInt α ≤ X.universallyLaurent α := by
  intro F hF
  simp only [PositiveSpace.universallyLaurentInt, PositiveSpace.universallyLaurent,
    Subring.mem_iInf, Subring.mem_comap] at hF ⊢
  intro β f
  obtain ⟨p, hp⟩ := hF β f
  exact ⟨_, hp⟩

/-- Chart independence: for `g : α ⟶ α'`, `F ∈ L(X)` at `α'` iff `ψ_g^* F ∈ L(X)` at `α`.
Catalogue: qt-con-prescheme-of-a-positive-space-and-its-ring-of-universally-la. -/
theorem pullback_mem_universallyLaurentInt_iff (X : PositiveSpace.{0}) {α α' : X.G}
    (g : α ⟶ α') (F : (torusScheme ℚ (X.ψ.obj α').Λ).functionField) :
    (X.ψ.map g).pullback F ∈ X.universallyLaurentInt α ↔ F ∈ X.universallyLaurentInt α' := by
  have key : ∀ (β : X.G) (f : β ⟶ α), (X.ψ.map f).pullback ((X.ψ.map g).pullback F) =
      (X.ψ.map (f ≫ g)).pullback F := fun β f => by rw [X.ψ.map_comp]; rfl
  simp only [PositiveSpace.universallyLaurentInt, Subring.mem_iInf, Subring.mem_comap,
    RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  constructor
  · intro h β f
    have hf := h β (f ≫ Groupoid.inv g)
    rwa [key, Category.assoc, Groupoid.inv_comp, Category.comp_id] at hf
  · intro h β f
    rw [key]
    exact h β (f ≫ g)

/-- Chart independence: `ψ_g^*` restricts to a ring isomorphism `L(X)_{α'} ≃ L(X)_α`, so
`Spec L(X)` does not depend on the base chart.
Catalogue: qt-con-prescheme-of-a-positive-space-and-its-ring-of-universally-la. -/
theorem universallyLaurentInt_map_pullback (X : PositiveSpace.{0}) {α α' : X.G} (g : α ⟶ α') :
    (X.universallyLaurentInt α').map (X.ψ.map g).pullback.toRingHom = X.universallyLaurentInt α ∧
      Nonempty (X.universallyLaurentInt α' ≃+* X.universallyLaurentInt α) := by
  have hmap : (X.universallyLaurentInt α').map (X.ψ.map g).pullback.toRingHom =
      X.universallyLaurentInt α := by
    ext y
    constructor
    · rintro ⟨F, hF, rfl⟩
      exact (PositiveSpaceSanity.pullback_mem_universallyLaurentInt_iff X g F).mpr hF
    · intro hy
      refine ⟨(X.ψ.map g).pullback.symm y, ?_, (X.ψ.map g).pullback.apply_symm_apply y⟩
      refine (PositiveSpaceSanity.pullback_mem_universallyLaurentInt_iff X g _).mp ?_
      rwa [RingEquiv.apply_symm_apply]
  exact ⟨hmap, ⟨RingEquiv.trans (RingEquiv.subringMap (s := X.universallyLaurentInt α')
    (X.ψ.map g).pullback) (RingEquiv.subringCongr hmap)⟩⟩

/-- The ring of global functions on `Spec L(X)` is `L(X)`.
Catalogue: qt-con-prescheme-of-a-positive-space-and-its-ring-of-universally-la. -/
theorem affineClosureInt_globalSections (X : PositiveSpace) (α : X.G) :
    Nonempty (Γ(X.affineClosureInt α, ⊤) ≅ CommRingCat.of (X.universallyLaurentInt α)) :=
  ⟨Scheme.ΓSpecIso _⟩

/-- The point `ψ_*(ε)` of `𝔾_m(ℤ^t)`, `ψ` the inversion and `ε` the point `x = ε`, has coordinate
`v` on the character `x^v`. -/
theorem inversionPoint_character (v : ℤ) :
    (PositiveTorus.Point.map Model.gmInversion Model.epsilonPoint).toFun (gm.character v) =
      Tropical.trop (OrderDual.toDual v) := by
  change Model.epsilonPointAux.toFun ⟨latticeTorus.monomialPullback (AddEquiv.neg ℤ)
    (algebraMap (AddMonoidAlgebra ℚ ℤ) _ (AddMonoidAlgebra.single v 1)), _⟩ = _
  change Tropical.trop (OrderDual.toDual (-(Model.epsilonEmbedding
    (latticeTorus.monomialPullback (AddEquiv.neg ℤ) (algebraMap (AddMonoidAlgebra ℚ ℤ) _
      (AddMonoidAlgebra.single v 1)))).order)) = _
  rw [latticeTorus.monomialPullback_algebraMap, Model.epsilonEmbedding,
    IsFractionRing.lift_algebraMap,
    show AddMonoidAlgebra.domCongr ℚ ℚ (AddEquiv.neg ℤ) (AddMonoidAlgebra.single v 1) =
      AddMonoidAlgebra.single (-v) 1 from AddMonoidAlgebra.domCongr_single _ _ _,
    Model.laurentEmbedding_single, HahnSeries.order_single one_ne_zero, neg_neg]

/-- FG, p. 4: a positive map whose inverse substitution is not positive still induces
`ψ_* : H(P) → H′(P)`. For `x′ = x + 1` on `𝔾_m` (inverse `x − 1`, not positive) the tropicalization
`ψ^t` on `𝔾_m(ℤ^t) = ℤ` is `a ↦ max(0, a)`: at the point with coordinate `+1` it takes the value
`+1` on `x`, not the origin's `0`. No isomorphism of `Pos` has this pullback.
Catalogue: qt-def-tropicalization. -/
theorem tropicalMap_add_one_coordinate :
    ∃ φ : PositiveMap ({ Λ := ℤ } : PositiveTorus) { Λ := ℤ },
      (φ.pullback (PositiveTorus.character { Λ := ℤ } 1) : (torusScheme ℚ ℤ).functionField) =
      algebraMap (AddMonoidAlgebra ℚ ℤ) (torusScheme ℚ ℤ).functionField
        (AddMonoidAlgebra.single 1 1) + 1 ∧
      ∃ l : PositiveTorus.Point ({ Λ := ℤ } : PositiveTorus) (Tropical ℤᵒᵈ),
        (φ.tropicalMap ℤ l).toFun (PositiveTorus.character { Λ := ℤ } 1) =
          Tropical.trop (OrderDual.toDual 1) := by
  refine ⟨PositiveSpaceSanity.Shift.shiftMap, PositiveSpaceSanity.Shift.shiftPullback_x,
    PositiveTorus.Point.map Model.gmInversion Model.epsilonPoint, ?_⟩
  have e := (PositiveTorus.Point.map Model.gmInversion Model.epsilonPoint).map_add'
    (gm.character (1 : ℤ)) (gm.character (0 : ℤ)) ⟨_, PositiveSpaceSanity.Shift.x_add_one_mem⟩ (by
      change algebraMap (AddMonoidAlgebra ℚ ℤ) (torusScheme ℚ ℤ).functionField
          (AddMonoidAlgebra.single 1 1) + 1 =
        algebraMap (AddMonoidAlgebra ℚ ℤ) (torusScheme ℚ ℤ).functionField
          (AddMonoidAlgebra.single 1 1) +
        algebraMap (AddMonoidAlgebra ℚ ℤ) (torusScheme ℚ ℤ).functionField
          (AddMonoidAlgebra.single 0 1)
      rw [← AddMonoidAlgebra.one_def, map_one])
  rw [PositiveSpaceSanity.inversionPoint_character, PositiveSpaceSanity.inversionPoint_character,
    ← Tropical.trop_min, ← toDual_max, max_eq_left zero_le_one] at e
  refine Eq.trans ?_ e
  exact congrArg (PositiveTorus.Point.map Model.gmInversion Model.epsilonPoint).toFun
    (Subtype.ext PositiveSpaceSanity.Shift.shiftPullback_x)

/-- FG, p. 4, for the push-forward `ψ_*` of points itself: along `x′ = x + 1` on `𝔾_m`, a positive
map that is no isomorphism of `Pos`, some tropical point is moved to the point with coordinate
`+1` (the point with coordinate `+1`: `max(0, 1) = 1`). Read on the inverted coordinate `x⁻¹` the
value would be `−max(0, a) ≤ 0` at every point.
Catalogue: qt-def-p-points-x-p-of-a-positive-space. -/
theorem mapPos_add_one_coordinate :
    ∃ φ : PositiveMap ({ Λ := ℤ } : PositiveTorus) { Λ := ℤ },
      (φ.pullback (PositiveTorus.character { Λ := ℤ } 1) : (torusScheme ℚ ℤ).functionField) =
      algebraMap (AddMonoidAlgebra ℚ ℤ) (torusScheme ℚ ℤ).functionField
        (AddMonoidAlgebra.single 1 1) + 1 ∧
      ∃ l : PositiveTorus.Point ({ Λ := ℤ } : PositiveTorus) (Tropical ℤᵒᵈ),
        (PositiveTorus.Point.mapPos φ l).toFun
            (PositiveTorus.character { Λ := ℤ } 1) =
          Tropical.trop (OrderDual.toDual 1) :=
  tropicalMap_add_one_coordinate

end PositiveSpaceSanity

namespace PositiveSpaceSanity

/-- Test for the character `X^v`: on `𝔾_m²`, the character of `v = 2e₀` is the square `x²` of
the first coordinate (`X^{2e₀} = X^{e₀} X^{e₀}`). A constant character `1`, or
one forgetting the exponent, would not give `x²`.
Catalogue: qt-def-convex-function. -/
theorem character_twoCoordinate :
    ((PositiveTorus.standard 2).character (Finsupp.single 0 2) : RankTwo.K2) =
      algebraMap (𝕃 2) RankTwo.K2 (𝕩 (0 : Fin 2)) *
        algebraMap (𝕃 2) RankTwo.K2 (𝕩 (0 : Fin 2)) := by
  rw [← map_mul, AddMonoidAlgebra.single_mul_single, ← Finsupp.single_add, one_mul]
  rfl

/-- Test for the groupoid `PositiveTorus.Birational` of isomorphisms of `Pos`: in it the torus
`𝔾_m` has the inversion `x ↦ x⁻¹` (the rank-one cluster `𝒳`-mutation) as an automorphism of order
exactly two: it is not the identity and its square is. A groupoid with only identities, or one
forgetting the pullbacks, fails one half.
Catalogue: qt-def-positive-space. -/
theorem birational_gm_inversion_order_two :
    (Model.gmInversion : gmB ⟶ gmB) ≠ 𝟙 gmB ∧
      (Model.gmInversion ≫ Model.gmInversion : gmB ⟶ gmB) = 𝟙 gmB := by
  refine ⟨fun h => gmInversionMap_prepWitness_ne_id ?_, Model.gmInversion_comp_self⟩
  change PositiveTorus.Birational.toPos.map (X := gmB) (Y := gmB) Model.gmInversion = _
  rw [h, CategoryTheory.Functor.map_id]
  rfl

/-- Test for the inclusion `toPos` of the isomorphisms of `Pos` into `Pos`: the positive map of
the inversion of `𝔾_m` pulls the character `x²` back to `x⁻²` (`X^v ↦ X^{-v}`).
The identity would leave `x²` alone.
Catalogue: qt-def-positive-space. -/
theorem toPos_gmInversion_character_two :
    (PositiveTorus.Birational.toPos.map (X := gmB) (Y := gmB) Model.gmInversion).pullback
      (gm.character (2 : ℤ)) = gm.character (-2 : ℤ) := by
  apply Subtype.ext
  change latticeTorus.monomialPullback (AddEquiv.neg ℤ)
    (algebraMap (AddMonoidAlgebra ℚ ℤ) _ (AddMonoidAlgebra.single 2 1)) =
      algebraMap (AddMonoidAlgebra ℚ ℤ) _ (AddMonoidAlgebra.single (-2) 1)
  rw [latticeTorus.monomialPullback_algebraMap, AddMonoidAlgebra.domCongr_single]
  rfl

/-- Test for the tautological space `θ(G, H)`: over the two-chart chaotic groupoid, the chart
tori of `θ(G, 𝔾_m)` have lattice of rank `1` and those of `θ(G, 𝔾_m²)` rank `2` (`ℤ` and `ℤ²`). A tautological space that forgets `H` (a fixed torus) fails one of the two.
Catalogue: qt-def-as-a-tautological-positive-space-functor. -/
theorem tautological_chart_finrank :
    Module.finrank ℤ ((PositiveSpace.tautological (Chaotic Bool) gm).ψ.obj
        (Chaotic.of true)).Λ = 1 ∧
      Module.finrank ℤ ((PositiveSpace.tautological (Chaotic Bool)
        (PositiveTorus.standard 2)).ψ.obj (Chaotic.of false)).Λ = 2 := by
  constructor
  · exact Module.finrank_self ℤ
  · change Module.finrank ℤ (Fin 2 →₀ ℤ) = 2
    rw [Module.finrank_finsupp_self, Fintype.card_fin]

/-- Test for the `ℚ`-form `L(X)` of universally Laurent polynomials, on the two-chart `𝔾_m²`
glued by `x ↦ x, y ↦ y(1 + x)`, base chart `false`: the coordinate `x` is universally Laurent
(both transitions fix it), while `(1 + x)⁻¹` is not (it is not even a Laurent polynomial in the
chart itself: `a(1 + x) = 1` fails at `x = −1, y = 1`). `L(X) = ℚ(x, y)` or `L(X) = 0` fails one
half.
Catalogue: qt-con-prescheme-of-a-positive-space-and-its-ring-of-universally-la. -/
theorem universallyLaurent_rankTwo_x_inv :
    algebraMap (𝕃 2) RankTwo.K2 (𝕩 (0 : Fin 2)) ∈
        RankTwo.rankTwoSpace.universallyLaurent (Chaotic.of false) ∧
      (1 + algebraMap (𝕃 2) RankTwo.K2 (𝕩 (0 : Fin 2)))⁻¹ ∉
        RankTwo.rankTwoSpace.universallyLaurent (Chaotic.of false) := by
  constructor
  · have key : ∀ b : Bool, (RankTwo.chartMap b).pullback
        (algebraMap (𝕃 2) RankTwo.K2 (𝕩 (0 : Fin 2))) =
          algebraMap (𝕃 2) RankTwo.K2 (𝕩 (0 : Fin 2)) := by
      intro b
      cases b
      · rfl
      · exact RankTwo.rankTwoPullback_x0
    refine Subring.mem_iInf.mpr fun β => Subring.mem_iInf.mpr fun _ => ?_
    refine Subring.mem_comap.mpr ⟨𝕩 (0 : Fin 2), ?_⟩
    exact (key β).symm
  · intro h
    obtain ⟨a, ha⟩ := universallyLaurent_le RankTwo.rankTwoSpace (Chaotic.of false) h
    let a' : 𝕃 2 := a
    change algebraMap (𝕃 2) RankTwo.K2 a' = (1 + algebraMap (𝕃 2) RankTwo.K2 (𝕩 (0 : Fin 2)))⁻¹
      at ha
    have e : algebraMap (𝕃 2) RankTwo.K2 (a' * RankTwo.u2) = algebraMap (𝕃 2) RankTwo.K2 1 := by
      rw [map_mul, ha, RankTwo.u2, map_add, map_one,
        inv_mul_cancel₀ RankTwo.one_add_x0_ne_zero]
    have e' := congrArg RankTwo.evalNegOne (IsFractionRing.injective _ _ e)
    rw [map_mul, RankTwo.evalNegOne_u2, mul_zero, map_one] at e'
    exact zero_ne_one e'

/-- Test for the points functor `α ↦ H_α(P)`: in `𝔾_m / (ℤ/2)` over `ℤ^t`, the loop sends the
point `x = ε` (coordinate `−1` on `x`) to the point with coordinate `+1` on `x` (the inversion pulls `x` back to `x⁻¹`, of valuation `+1`). A functor sending every morphism to the
identity would leave the value `−1`.
Catalogue: qt-def-p-points-x-p-of-a-positive-space. -/
theorem pointsFunctor_loop_epsilonPoint :
    PositiveTorus.Point.toFun
        ((gmModInversion.pointsFunctor (Tropical ℤᵒᵈ)).map z2Loop Model.epsilonPoint)
        (gm.character (1 : ℤ)) = Tropical.trop (OrderDual.toDual (1 : ℤ)) := by
  rw [show (gmModInversion.pointsFunctor (Tropical ℤᵒᵈ)).map z2Loop Model.epsilonPoint =
    PositiveTorus.Point.map Model.gmInversion Model.epsilonPoint from rfl]
  exact inversionPoint_character 1

/-- Guard for the positive space of a `Γ`-equivariant atlas, at the edge `Γ = Unit`: there is
nothing to make equivariant, and the definition gives a space with trivial fundamental group whose
every chart is the torus `𝔾_mⁿ`, as the plain atlas space does.
Catalogue: qt-def-positive-space. -/
theorem toPositiveSpaceOfEquivariant_unit_guard {Y : Scheme.{0}} [IrreducibleSpace Y] {n : ℕ}
    (A : PositiveAtlas Y n) [MulAction Unit A.Index] (ρ : Unit →* Aut Y)
    (hA : A.IsEquivariant Unit ρ) :
    (∀ (α : (A.toPositiveSpaceOfEquivariant hA).G) (γ : Aut α), γ = 1) ∧
      ∀ α, (A.toPositiveSpaceOfEquivariant hA).ψ.obj α = PositiveTorus.standard n :=
  ⟨fun _ _ => Iso.ext rfl, fun _ => rfl⟩

end PositiveSpaceSanity

namespace PositiveSpaceSanity

/-- Test for the positive functions `Q₊(H)` of a torus, on `𝔾_m` (lattice `ℤ`): `x + 1` is
positive (a ratio of Laurent polynomials with coefficients `≥ 0`), while the constant `−1` is not
(the reason: `−1 · b = a` with `a, b` of coefficients `≥ 0` forces `a = 0`). The empty set fails
the first half, the whole function field fails the second.
Catalogue: qt-def-positive-space. -/
theorem positiveFunctions_xAddOne_negOne :
    algebraMap (AddMonoidAlgebra ℚ ℤ) Shift.K1 (AddMonoidAlgebra.single 1 1) + 1 ∈
        Shift.H1.positiveFunctions ∧
      (-1 : Shift.K1) ∉ Shift.H1.positiveFunctions := by
  refine ⟨Shift.x_add_one_mem, ?_⟩
  rintro ⟨a, b, ha, -, ha', hb', h⟩
  have e : a = -b := by
    refine IsFractionRing.injective (AddMonoidAlgebra ℚ ℤ) Shift.K1 ?_
    rw [map_neg, ← h, neg_one_mul]
  refine ha (AddMonoidAlgebra.coeff_eq_zero.mp (Finsupp.ext fun v => ?_))
  have h3 : a.coeff v = -b.coeff v := by
    rw [e, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply]
  have h4 := ha' v
  have h5 := hb' v
  show a.coeff v = 0
  linarith

/-- Test for the set `X(P)` at a base chart, on `𝔾_m / (ℤ/2)` (inversion) over `ℤ^t`: it holds
two different points, the point `x = ε` (coordinate `−1` on `x`) and its image under the inversion
(coordinate `+1`) (not proved here). A one-point or empty set of points fails it.
Catalogue: qt-def-p-points-x-p-of-a-positive-space. -/
theorem points_gmModInversion_nontrivial :
    Nontrivial (gmModInversion.points Z2.pt (Tropical ℤᵒᵈ)) := by
  refine ⟨⟨Model.epsilonPoint, PositiveTorus.Point.map Model.gmInversion Model.epsilonPoint,
    fun h => ?_⟩⟩
  have h1 := congrArg (fun l : gm.Point (Tropical ℤᵒᵈ) => l.toFun (gm.character (1 : ℤ))) h
  rw [Model.epsilonPoint_character_one] at h1
  exact absurd (OrderDual.toDual.injective
    (Tropical.trop_injective (h1.trans (inversionPoint_character 1)))) (by decide)

/-- Test for the chart map `H_α(P) → X(P)`, on `𝔾_m / (ℤ/2)` over `ℤ^t`: read along the loop, the
point `x = ε` (coordinate `−1` on `x`) becomes the point with coordinate `+1` (the inversion pulls
`x` back to `x⁻¹`, of valuation `+1`); read along the identity it keeps `−1` (not proved here). A
chart map that ignores the morphism, or sends everything to the origin, fails one half.
Catalogue: qt-def-p-points-x-p-of-a-positive-space. -/
theorem ofChart_gmModInversion_epsilonPoint :
    PositiveTorus.Point.toFun (gmModInversion.ofChart z2Loop Model.epsilonPoint)
        (gm.character (1 : ℤ)) = Tropical.trop (OrderDual.toDual 1) ∧
      PositiveTorus.Point.toFun (gmModInversion.ofChart (𝟙 Z2.pt) Model.epsilonPoint)
        (gm.character (1 : ℤ)) = Tropical.trop (OrderDual.toDual (-1)) :=
  ⟨inversionPoint_character 1, Model.epsilonPoint_character_one⟩

/-- Test for the action of the fundamental group on `X(P)`, on `𝔾_m / (ℤ/2)` over `ℤ^t`: the
loop sends the point `x = ε` (coordinate `−1` on `x`) to the point with coordinate `+1` (`x ↦ x⁻¹` negates the tropical coordinate). The trivial action would leave `−1`.
Catalogue: qt-def-p-points-x-p-of-a-positive-space. -/
theorem fundamentalGroupAction_loop_epsilonPoint :
    PositiveTorus.Point.toFun (gmModInversion.fundamentalGroupAction Z2.pt (Tropical ℤᵒᵈ)
        ⟨z2Loop, z2Loop, rfl, rfl⟩ Model.epsilonPoint) (gm.character (1 : ℤ)) =
      Tropical.trop (OrderDual.toDual 1) :=
  inversionPoint_character 1

/-- Test for convexity on `X(ℤ^t)`, on `𝔾_m / (ℤ/2)` (inversion): `|a|`, `a` the coordinate on
`x`, is convex in both charts (the loop reads `a` as the coordinate on `x⁻¹`, and
`|b + c| ≤ |b| + |c|`), while `−|a|` is not: at `l₁ = ε` (coordinate `−1`), `l₂` its inverse
(`+1`), `l₃` the origin (their product, coordinate `0`), `0 ≤ −1 − 1` fails (not proved here).
The reversed inequality
holds for `−|a|` and fails for `|a|`.
Catalogue: qt-def-convex-function. -/
theorem isConvex_gmModInversion_abs :
    gmModInversion.IsConvex Z2.pt ℤ
        (fun l => |OrderDual.ofDual (Tropical.untrop (l.toFun (gm.character (1 : ℤ))))|) ∧
      ¬ gmModInversion.IsConvex Z2.pt ℤ
        (fun l => -|OrderDual.ofDual (Tropical.untrop (l.toFun (gm.character (1 : ℤ))))|) := by
  constructor
  · intro α f l₁ l₂ l₃ h
    have hs : ∃ s : ℤ, ∀ l : gm.Point (Tropical ℤᵒᵈ),
        PositiveTorus.Point.toFun (gmModInversion.ofChart f l) (gm.character (1 : ℤ)) =
          l.toFun (gm.character s) := by
      cases f
      · exact ⟨1, fun l => rfl⟩
      · exact ⟨-1, fun l => congrArg l.toFun gmInversionMap_prepWitness_character_one⟩
    obtain ⟨s, hs⟩ := hs
    have e : OrderDual.ofDual (Tropical.untrop (l₃.toFun (gm.character s))) =
        OrderDual.ofDual (Tropical.untrop (l₁.toFun (gm.character s))) +
          OrderDual.ofDual (Tropical.untrop (l₂.toFun (gm.character s))) :=
      congrArg (fun t : Tropical ℤᵒᵈ => OrderDual.ofDual (Tropical.untrop t)) (h s)
    dsimp only
    rw [hs l₃, hs l₁, hs l₂, e]
    exact abs_add_le _ _
  · intro h
    have heps : ∀ v : ℤ, Model.epsilonPoint.toFun (gm.character v) =
        Tropical.trop (OrderDual.toDual (-v)) := fun v => by
      change Tropical.trop (OrderDual.toDual (-(Model.epsilonEmbedding
        (algebraMap (AddMonoidAlgebra ℚ ℤ) _ (AddMonoidAlgebra.single v 1))).order)) = _
      rw [Model.epsilonEmbedding, IsFractionRing.lift_algebraMap, Model.laurentEmbedding_single,
        HahnSeries.order_single one_ne_zero]
    have key := h Z2.pt (𝟙 Z2.pt) Model.epsilonPoint
      (PositiveTorus.Point.map Model.gmInversion Model.epsilonPoint) (origin gm ℤ) (fun v => by
        change (1 : Tropical ℤᵒᵈ) = Model.epsilonPoint.toFun (gm.character v) *
          (PositiveTorus.Point.map Model.gmInversion Model.epsilonPoint).toFun (gm.character v)
        rw [heps v, inversionPoint_character v, ← Tropical.trop_add]
        change (1 : Tropical ℤᵒᵈ) = Tropical.trop (OrderDual.toDual (-v + v))
        rw [neg_add_cancel]
        rfl)
    change -|OrderDual.ofDual (Tropical.untrop ((origin gm ℤ).toFun (gm.character (1 : ℤ))))| ≤
      -|OrderDual.ofDual (Tropical.untrop (Model.epsilonPoint.toFun (gm.character (1 : ℤ))))| +
        -|OrderDual.ofDual (Tropical.untrop ((PositiveTorus.Point.map Model.gmInversion
          Model.epsilonPoint).toFun (gm.character (1 : ℤ))))| at key
    rw [heps 1, inversionPoint_character 1] at key
    change -|(0 : ℤ)| ≤ -|(-1 : ℤ)| + -|(1 : ℤ)| at key
    norm_num at key

/-- Test for the monomial pullback `X^v ↦ X^{e v}` of a lattice isomorphism, at `e = −1` on `ℤ`:
it sends `x + 1` to `x⁻¹ + 1`. The identity leaves `x + 1`, the zero map sends it
to `0`.
Catalogue: qt-def-positive-space. -/
theorem monomialPullback_neg_xAddOne :
    latticeTorus.monomialPullback (AddEquiv.neg ℤ)
        (algebraMap (AddMonoidAlgebra ℚ ℤ) (torusScheme ℚ ℤ).functionField
          (AddMonoidAlgebra.single 1 1) + 1) =
      (algebraMap (AddMonoidAlgebra ℚ ℤ) (torusScheme ℚ ℤ).functionField
          (AddMonoidAlgebra.single 1 1))⁻¹ + 1 := by
  rw [map_add, map_one, latticeTorus.monomialPullback_algebraMap,
    AddMonoidAlgebra.domCongr_single]
  congr 1
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← map_mul, AddMonoidAlgebra.single_mul_single]
  change algebraMap (AddMonoidAlgebra ℚ ℤ) (torusScheme ℚ ℤ).functionField
    (AddMonoidAlgebra.single ((-1 : ℤ) + 1) (1 * 1)) = 1
  rw [neg_add_cancel, one_mul, ← AddMonoidAlgebra.one_def, map_one]

/-- Test for the pullback `f^*` on the function field of an automorphism `f`, on `𝔾_m =
Spec ℚ[x^{±1}]` with `f = Spec` of the inversion `x ↦ x⁻¹` of `ℚ[x^{±1}]`: `f^*` sends the
coordinate `x` to `x⁻¹` (on the generic point `f^*` extends the ring map that
defines `f`). The identity of `K(𝔾_m)` would leave `x`, the zero map would send it to `0`.
Catalogue: qt-def-positive-space. -/
theorem functionFieldMap_inversion_x :
    (Scheme.Hom.functionFieldPullbackSelf (Y := torusScheme ℚ ℤ)
      (Spec.map (RingEquiv.toCommRingCatIso
        (AddMonoidAlgebra.domCongr ℚ ℚ (AddEquiv.neg ℤ)).toRingEquiv).hom)).hom
        (algebraMap (AddMonoidAlgebra ℚ ℤ) (torusScheme ℚ ℤ).functionField
          (AddMonoidAlgebra.single 1 1)) =
      algebraMap (AddMonoidAlgebra ℚ ℤ) (torusScheme ℚ ℤ).functionField
        (AddMonoidAlgebra.single (-1) 1) := by
  have key : StructureSheaf.toStalk (AddMonoidAlgebra ℚ ℤ) (genericPoint (torusScheme ℚ ℤ)) ≫
      Scheme.Hom.functionFieldPullbackSelf (Y := torusScheme ℚ ℤ)
        (Spec.map (RingEquiv.toCommRingCatIso
          (AddMonoidAlgebra.domCongr ℚ ℚ (AddEquiv.neg ℤ)).toRingEquiv).hom) =
      (RingEquiv.toCommRingCatIso
          (AddMonoidAlgebra.domCongr ℚ ℚ (AddEquiv.neg ℤ)).toRingEquiv).hom ≫
        StructureSheaf.toStalk (AddMonoidAlgebra ℚ ℤ) (genericPoint (torusScheme ℚ ℤ)) := by
    rw [Scheme.Hom.functionFieldPullbackSelf]
    erw [StructureSheaf.toStalk_stalkSpecializes_assoc]
    erw [stalkMap_toStalk]
  have h := congrArg (fun g => g.hom (AddMonoidAlgebra.single (1 : ℤ) (1 : ℚ))) key
  refine h.trans ?_
  change (StructureSheaf.toStalk (AddMonoidAlgebra ℚ ℤ) (genericPoint (torusScheme ℚ ℤ))).hom
    (AddMonoidAlgebra.domCongr ℚ ℚ (AddEquiv.neg ℤ) (AddMonoidAlgebra.single 1 1)) = _
  rw [AddMonoidAlgebra.domCongr_single]
  rfl

end PositiveSpaceSanity

namespace PositiveSpaceSanity

universe u w

/-- In a groupoid whose automorphism groups are trivial, any two morphisms with the same ends are
equal. -/
theorem hom_eq_of_aut_eq_one {G : Type u} [Groupoid.{u} G] (h : ∀ (α : G) (γ : Aut α), γ = 1)
    {α β : G} (f g : α ⟶ β) : f = g := by
  have e := congrArg Iso.hom (h α ⟨f ≫ Groupoid.inv g, g ≫ Groupoid.inv f, by simp, by simp⟩)
  change f ≫ Groupoid.inv g = 𝟙 α at e
  calc f = f ≫ Groupoid.inv g ≫ g := by simp
    _ = g := by rw [← Category.assoc, e, Category.id_comp]

/-- The values of a point at the characters multiply: `l(X^{v+w}) = l(X^v) l(X^w)`, so restriction
to characters lands in the group homomorphisms `Λ → (P, ·)`.
Catalogue: qt-def-p-points-x-p-of-a-positive-space. -/
theorem point_toFun_character_add (H : PositiveTorus) {P : Type w}
    [ClusterAlgebra.CoefficientSemifield P] (l : H.Point P) (v w : H.Λ) :
    l.toFun (H.character (v + w)) = l.toFun (H.character v) * l.toFun (H.character w) := by
  refine l.map_mul' _ _ _ ?_
  change algebraMap _ _ _ = algebraMap _ _ _ * algebraMap _ _ _
  rw [← map_mul, AddMonoidAlgebra.single_mul_single, mul_one]

/-- Compatible collections: when every
automorphism group of the coordinate groupoid is trivial, a collection `{p_α ∈ H_α(P)}` with
`ψ_{f,*} p_α = p_β` for every
`f : α ⟶ β` is the same as its value at the base chart `α₀`, a point of `X(P)`. Without the
hypothesis this fails: see `not_surjective_compatible_gmModInversion`.
Catalogue: qt-def-p-points-x-p-of-a-positive-space. -/
theorem bijective_compatible {P : Type w} [ClusterAlgebra.CoefficientSemifield P]
    (X : PositiveSpace.{u}) (h : ∀ (α : X.G) (γ : Aut α), γ = 1) (α₀ : X.G) :
    Function.Bijective (fun p : {p : ∀ α, (X.ψ.obj α).Point P //
      ∀ {α β : X.G} (f : α ⟶ β), PositiveTorus.Point.map (X.ψ.map f) (p α) = p β} =>
      (p.1 α₀ : X.points α₀ P)) := by
  have hcomp : ∀ {α β γ : X.G} (f : α ⟶ β) (g : β ⟶ γ) (l : (X.ψ.obj α).Point P),
      PositiveTorus.Point.map (X.ψ.map (f ≫ g)) l =
        PositiveTorus.Point.map (X.ψ.map g) (PositiveTorus.Point.map (X.ψ.map f) l) := by
    intro α β γ f g l
    rw [X.ψ.map_comp]
    rfl
  have hid : ∀ (α : X.G) (l : (X.ψ.obj α).Point P),
      PositiveTorus.Point.map (X.ψ.map (𝟙 α)) l = l := by
    intro α l
    rw [X.ψ.map_id]
    rfl
  have hne := nonempty_hom_of_preconnected_groupoid (G := X.G)
  constructor
  · rintro ⟨p, hp⟩ ⟨q, hq⟩ hpq
    refine Subtype.ext (funext fun α => ?_)
    obtain ⟨e⟩ := hne α₀ α
    change p α₀ = q α₀ at hpq
    change p α = q α
    rw [← hp e, ← hq e, hpq]
  · intro l
    let e : ∀ α, α₀ ⟶ α := fun α => (hne α₀ α).some
    refine ⟨⟨fun α => PositiveTorus.Point.map (X.ψ.map (e α)) l, fun {α β} f => ?_⟩, ?_⟩
    · rw [← hcomp, hom_eq_of_aut_eq_one h (e α ≫ f) (e β)]
    · change PositiveTorus.Point.map (X.ψ.map (e α₀)) l = l
      rw [hom_eq_of_aut_eq_one h (e α₀) (𝟙 α₀), hid]

/-- The hypothesis of `bijective_compatible` is needed: in `𝔾_m / (ℤ/2)` the tropical point
`x = ε` of `X(ℤ^t)` is the value of no compatible collection, since the loop moves it.
Catalogue: qt-def-p-points-x-p-of-a-positive-space. -/
theorem not_surjective_compatible_gmModInversion :
    ¬ Function.Surjective (fun p : {p : ∀ α, (gmModInversion.ψ.obj α).Point (Tropical ℤᵒᵈ) //
      ∀ {α β : gmModInversion.G} (f : α ⟶ β),
        PositiveTorus.Point.map (gmModInversion.ψ.map f) (p α) = p β} =>
      (p.1 Z2.pt : gmModInversion.points Z2.pt (Tropical ℤᵒᵈ))) := by
  intro hs
  obtain ⟨⟨p, hp⟩, e⟩ := hs Model.epsilonPoint
  change p Z2.pt = Model.epsilonPoint at e
  apply epsilonPoint_map_inversion_ne
  have h := hp z2Loop
  rw [e] at h
  exact h

/-- `ψ_*` in coordinates, for `ψ : x ↦ x, y ↦ y(1 + x)` of `𝔾_m²`: the point `ψ_* l` takes at `y`
the value `l(y)(1 + l(x))`, over any semifield `P`; it fixes the direction of `ψ_*` (the inverse
`y ↦ y(1 + x)⁻¹` would give `l(y)(1 + l(x))⁻¹`).
Catalogue: qt-def-p-points-x-p-of-a-positive-space. -/
theorem point_map_rankTwoIso_x1 {P : Type w} [ClusterAlgebra.CoefficientSemifield P]
    (l : (PositiveTorus.standard 2).Point P) :
    (PositiveTorus.Point.map RankTwo.rankTwoIso l).toFun
        ((PositiveTorus.standard 2).character (Finsupp.single 1 1)) =
      l.toFun ((PositiveTorus.standard 2).character (Finsupp.single 1 1)) *
        (1 + l.toFun ((PositiveTorus.standard 2).character (Finsupp.single 0 1))) := by
  have one_mem : (1 : RankTwo.K2) ∈ latticeTorus.positiveRationalFunctions (Fin 2 →₀ ℤ) := by
    have h := ((PositiveTorus.standard 2).character 0).2
    rwa [show ((PositiveTorus.standard 2).character 0 : RankTwo.K2) = 1 by
      change algebraMap _ _ _ = _; rw [← AddMonoidAlgebra.one_def, map_one]] at h
  let one : (PositiveTorus.standard 2).positiveFunctions := ⟨1, one_mem⟩
  let c0 := (PositiveTorus.standard 2).character (Finsupp.single 0 1)
  let c1 := (PositiveTorus.standard 2).character (Finsupp.single 1 1)
  let g : (PositiveTorus.standard 2).positiveFunctions := ⟨_, RankTwo.one_add_x0_mem⟩
  have h1 : l.toFun one = 1 := mul_eq_left.mp (l.map_mul' one one one (mul_one _).symm).symm
  have hg : l.toFun g = 1 + l.toFun c0 := by rw [l.map_add' one c0 g rfl, h1]
  rw [← hg]
  exact l.map_mul' c1 g _ RankTwo.rankTwoPullback_x1

/-- The functor `ψ_X^P` of the two-chart space of `𝔾_m²` on the morphism from chart `true` to chart
`false`: at `y` it takes `l` to `l(y)(1 + l(x))`, over any semifield `P`.
Catalogue: qt-def-p-points-x-p-of-a-positive-space. -/
theorem pointsFunctor_rankTwoSpace_x1 {P : Type w} [ClusterAlgebra.CoefficientSemifield P]
    (l : (PositiveTorus.standard 2).Point P) :
    PositiveTorus.Point.toFun ((RankTwo.rankTwoSpace.pointsFunctor P).map
        (Chaotic.hom (.of true) (.of false)) l)
        ((PositiveTorus.standard 2).character (Finsupp.single 1 1)) =
      l.toFun ((PositiveTorus.standard 2).character (Finsupp.single 1 1)) *
        (1 + l.toFun ((PositiveTorus.standard 2).character (Finsupp.single 0 1))) :=
  point_map_rankTwoIso_x1 l

end PositiveSpaceSanity

namespace PositiveSpaceSanity

section IntegralClosure


/-- The embedding `ℤ[Λ] → ℚ(Λ)` of the integral Laurent polynomials in the function field. -/
def intEmbedding (Λ : Type) [AddCommGroup Λ] [Module.Free ℤ Λ] :
    AddMonoidAlgebra ℤ Λ →+* (torusScheme ℚ Λ).functionField :=
  (algebraMap (AddMonoidAlgebra ℚ Λ) (torusScheme ℚ Λ).functionField).comp
    (AddMonoidAlgebra.mapRingHom Λ (Int.castRingHom ℚ))

theorem intEmbedding_injective (Λ : Type) [AddCommGroup Λ] [Module.Free ℤ Λ] :
    Function.Injective (intEmbedding Λ) := by
  refine (IsFractionRing.injective (AddMonoidAlgebra ℚ Λ) _).comp fun p q h => ?_
  ext m
  have e := congrArg (fun r : AddMonoidAlgebra ℚ Λ => r.coeff m) h
  simpa only [AddMonoidAlgebra.coeff_mapRingHom, eq_intCast, Int.cast_inj] using e

/-- Agreement: for `θ(G, H)` every transition is the identity, so the integral `L(X)` is `ℤ[Λ]`,
the ring of regular functions of the split torus over `ℤ`, inside `ℚ(Λ)`.
Catalogue: qt-con-prescheme-of-a-positive-space-and-its-ring-of-universally-la. -/
theorem universallyLaurentInt_tautological (G : Type) [Groupoid.{0} G] [IsConnected G]
    (H : PositiveTorus) (α : G) :
    (PositiveSpace.tautological G H).universallyLaurentInt α = (intEmbedding H.Λ).range := by
  ext F
  simp only [PositiveSpace.universallyLaurentInt, Subring.mem_iInf, Subring.mem_comap]
  exact ⟨fun h => h α (𝟙 α), fun h _ _ => h⟩

/-- Instance: the coordinate `x` of `𝔾_m` is universally Laurent over `ℤ` in every tautological
space on `𝔾_m`. Fails if the integral ring is only the integer constants.
Catalogue: qt-con-prescheme-of-a-positive-space-and-its-ring-of-universally-la. -/
theorem x_mem_universallyLaurentInt :
    ∀ (G : Type) [Groupoid.{0} G] [IsConnected G] (α : G),
      algebraMap (AddMonoidAlgebra ℚ ℤ) (torusScheme ℚ ℤ).functionField
          (AddMonoidAlgebra.single 1 (1 : ℚ)) ∈
        (PositiveSpace.tautological G { Λ := ℤ }).universallyLaurentInt α := by
  intro G _ _ α
  rw [universallyLaurentInt_tautological]
  exact ⟨AddMonoidAlgebra.single 1 1, by
    rw [intEmbedding, RingHom.comp_apply, AddMonoidAlgebra.mapRingHom_single, map_one]⟩

/-- The affine closure of the tautological space on a torus `H` is that torus over `ℤ`: its ring of
global functions is `ℤ[Λ]`. Fails for the closure over `ℚ` or for a ring of constants.
Catalogue: qt-con-prescheme-of-a-positive-space-and-its-ring-of-universally-la. -/
theorem affineClosureInt_tautological (G : Type) [Groupoid.{0} G] [IsConnected G]
    (H : PositiveTorus) (α : G) :
    Nonempty (Γ((PositiveSpace.tautological G H).affineClosureInt α, ⊤) ≅
      CommRingCat.of (AddMonoidAlgebra ℤ H.Λ)) := by
  have e : AddMonoidAlgebra ℤ H.Λ ≃+* (PositiveSpace.tautological G H).universallyLaurentInt α :=
    (RingEquiv.ofBijective (intEmbedding H.Λ).rangeRestrict
      ⟨fun p q h => intEmbedding_injective H.Λ (congrArg Subtype.val h),
        (intEmbedding H.Λ).rangeRestrict_surjective⟩).trans
      (RingEquiv.subringCongr (universallyLaurentInt_tautological G H α).symm)
  exact ⟨Scheme.ΓSpecIso _ ≪≫ e.symm.toCommRingCatIso⟩

/-- The integral `L(X)` lies in `ℤ[Λ_α]` (the identity of `α` is among the transitions).
Catalogue: qt-con-prescheme-of-a-positive-space-and-its-ring-of-universally-la. -/
theorem universallyLaurentInt_le (X : PositiveSpace.{0}) (α : X.G) :
    X.universallyLaurentInt α ≤ (intEmbedding (X.ψ.obj α).Λ).range := by
  intro F hF
  simp only [PositiveSpace.universallyLaurentInt, Subring.mem_iInf, Subring.mem_comap] at hF
  have h := hF α (𝟙 α)
  rwa [X.ψ.map_id] at h

theorem domCongr_mapRingHom {Λ₁ Λ₂ : Type} [AddCommGroup Λ₁] [AddCommGroup Λ₂] (e : Λ₂ ≃+ Λ₁)
    (a : AddMonoidAlgebra ℤ Λ₂) :
    AddMonoidAlgebra.domCongr ℚ ℚ e (AddMonoidAlgebra.mapRingHom Λ₂ (Int.castRingHom ℚ) a) =
      AddMonoidAlgebra.mapRingHom Λ₁ (Int.castRingHom ℚ) (AddMonoidAlgebra.domCongr ℤ ℤ e a) := by
  ext m
  obtain ⟨w, rfl⟩ := e.surjective m
  simp [AddMonoidAlgebra.domCongr]

/-- A non-identity transition: for `𝔾_m / (ℤ/2)` the inversion preserves the integral Laurent
polynomials, so the integral `L(X)` is `ℤ[x^{±1}]`.
Catalogue: qt-con-prescheme-of-a-positive-space-and-its-ring-of-universally-la. -/
theorem universallyLaurentInt_gmModInversion :
    gmModInversion.universallyLaurentInt Z2.pt = (intEmbedding ℤ).range := by
  refine le_antisymm (universallyLaurentInt_le gmModInversion Z2.pt) ?_
  rintro _ ⟨a, rfl⟩
  refine Subring.mem_iInf.mpr fun β => Subring.mem_iInf.mpr fun (f : Bool) => ?_
  cases f
  · exact ⟨a, rfl⟩
  · refine ⟨AddMonoidAlgebra.domCongr ℤ ℤ (AddEquiv.neg ℤ) a, ?_⟩
    change algebraMap (AddMonoidAlgebra ℚ ℤ) (torusScheme ℚ ℤ).functionField
        (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)
          (AddMonoidAlgebra.domCongr ℤ ℤ (AddEquiv.neg ℤ) a)) =
      latticeTorus.monomialPullback (AddEquiv.neg ℤ) (algebraMap (AddMonoidAlgebra ℚ ℤ)
        (torusScheme ℚ ℤ).functionField (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) a))
    rw [← domCongr_mapRingHom]
    exact (latticeTorus.monomialPullback_algebraMap (AddEquiv.neg ℤ) _).symm

/-- In the two-chart `𝔾_m²` glued by `x ↦ x, y ↦ y(1 + x)` the coordinates `x` and `y` of the chart
`false` are universally Laurent over `ℤ`: in the chart `true` they read `x` and `y(1 + x)`.
Catalogue: qt-con-prescheme-of-a-positive-space-and-its-ring-of-universally-la. -/
theorem x_mem_universallyLaurentInt_rankTwo (j : Fin 2) :
    algebraMap (𝕃 2) RankTwo.K2 (𝕩 j) ∈
      RankTwo.rankTwoSpace.universallyLaurentInt (Chaotic.of false) := by
  have hx : ∀ i : Fin 2, algebraMap (𝕃 2) RankTwo.K2 (𝕩 i) =
      intEmbedding (Fin 2 →₀ ℤ) (AddMonoidAlgebra.single (Finsupp.single i 1) 1) := fun i => by
    rw [intEmbedding, RingHom.comp_apply, AddMonoidAlgebra.mapRingHom_single, map_one]
  refine Subring.mem_iInf.mpr fun β => Subring.mem_iInf.mpr fun f => Subring.mem_comap.mpr ?_
  rcases β with _ | _
  · change algebraMap (𝕃 2) RankTwo.K2 (𝕩 j) ∈ _
    exact ⟨_, (hx j).symm⟩
  · change RankTwo.rankTwoPullback (algebraMap (𝕃 2) RankTwo.K2 (𝕩 j)) ∈ _
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · rw [RankTwo.rankTwoPullback_x0]
      exact ⟨_, (hx 0).symm⟩
    · rw [RankTwo.rankTwoPullback_x1, hx 1, hx 0, ← map_one (intEmbedding (Fin 2 →₀ ℤ)),
        ← map_add, ← map_mul]
      exact ⟨_, rfl⟩


/-- In the two-chart `𝔾_m²` glued by `x ↦ x, y ↦ y(1 + x)`, `y⁻¹` is regular on the chart `false`
but not on the chart `true`, where it reads `y⁻¹(1 + x)⁻¹`: it is not universally Laurent, over
`ℚ` or over `ℤ`. Fails if `L(X)` only asks regularity on one chart.
Catalogue: qt-con-prescheme-of-a-positive-space-and-its-ring-of-universally-la. -/
theorem yInv_not_mem_universallyLaurent_rankTwo :
    algebraMap (𝕃 2) RankTwo.K2 (AddMonoidAlgebra.single (-Finsupp.single 1 1) 1) ∉
        RankTwo.rankTwoSpace.universallyLaurent (Chaotic.of false) ∧
      algebraMap (𝕃 2) RankTwo.K2 (AddMonoidAlgebra.single (-Finsupp.single 1 1) 1) ∉
        RankTwo.rankTwoSpace.universallyLaurentInt (Chaotic.of false) := by
  have key : algebraMap (𝕃 2) RankTwo.K2 (AddMonoidAlgebra.single (-Finsupp.single 1 1) 1) ∉
      RankTwo.rankTwoSpace.universallyLaurent (Chaotic.of false) := by
    intro hm
    let yInv : 𝕃 2 := AddMonoidAlgebra.single (-Finsupp.single 1 1) 1
    have hy : yInv * 𝕩 (1 : Fin 2) = 1 := by
      rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, one_mul, ← AddMonoidAlgebra.one_def]
    obtain ⟨a, ha⟩ := Subring.mem_comap.mp (Subring.mem_iInf.mp (Subring.mem_iInf.mp hm
      (Chaotic.of true)) (Chaotic.hom (Chaotic.of true) (Chaotic.of false)))
    let a' : 𝕃 2 := a
    change algebraMap (𝕃 2) RankTwo.K2 a' = RankTwo.rankTwoPullback (algebraMap _ _ yInv) at ha
    have e : algebraMap (𝕃 2) RankTwo.K2 (a' * (𝕩 (1 : Fin 2) * RankTwo.u2)) =
        algebraMap (𝕃 2) RankTwo.K2 1 := by
      have hx1 : RankTwo.rankTwoPullback (algebraMap _ _ (𝕩 (1 : Fin 2))) =
          algebraMap (𝕃 2) RankTwo.K2 (𝕩 (1 : Fin 2)) * algebraMap _ _ RankTwo.u2 := by
        rw [RankTwo.rankTwoPullback_x1, RankTwo.u2, map_add, map_one]
      rw [map_mul, map_mul, ha, ← hx1, ← map_mul RankTwo.rankTwoPullback,
        ← map_mul (algebraMap (𝕃 2) RankTwo.K2), hy, map_one, map_one]
    have e' := congrArg RankTwo.evalNegOne (IsFractionRing.injective _ _ e)
    rw [map_mul, map_mul, RankTwo.evalNegOne_u2, mul_zero, mul_zero, map_one] at e'
    exact zero_ne_one e'
  exact ⟨key, fun h => key (universallyLaurentInt_le_universallyLaurent _ _ h)⟩

end IntegralClosure

end PositiveSpaceSanity

namespace PositiveSpaceSanity

section Coordinates

universe w

namespace CharacterExt

section Ext

variable {H : PositiveTorus}

/-- A non-zero Laurent polynomial with non-negative coefficients is a positive function. -/
theorem algebraMap_mem {a : AddMonoidAlgebra ℚ H.Λ} (ha : a ≠ 0) (ha' : ∀ v, 0 ≤ a.coeff v) :
    algebraMap (AddMonoidAlgebra ℚ H.Λ) (torusScheme ℚ H.Λ).functionField a ∈
      H.positiveFunctions :=
  latticeTorus.map_mem_positiveRationalFunctions _ (fun v => (H.character v).2) ha ha'

/-- `c X^v` is a positive function for `c > 0`. -/
theorem single_mem (v : H.Λ) {c : ℚ} (hc : 0 < c) :
    algebraMap (AddMonoidAlgebra ℚ H.Λ) (torusScheme ℚ H.Λ).functionField (.single v c) ∈
      H.positiveFunctions := by
  classical
  refine algebraMap_mem (AddMonoidAlgebra.single_ne_zero.mpr hc.ne') fun w => ?_
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs <;> linarith

variable {M : Type*} [Mul M] [Add M] (F F' : H.positiveFunctions → M)
  (hadd : ∀ f g h : H.positiveFunctions,
    (h : (torusScheme ℚ H.Λ).functionField) = f + g → F h = F f + F g)
  (hadd' : ∀ f g h : H.positiveFunctions,
    (h : (torusScheme ℚ H.Λ).functionField) = f + g → F' h = F' f + F' g)
  (hmul : ∀ f g h : H.positiveFunctions,
    (h : (torusScheme ℚ H.Λ).functionField) = f * g → F h = F f * F g)
  (hmul' : ∀ f g h : H.positiveFunctions,
    (h : (torusScheme ℚ H.Λ).functionField) = f * g → F' h = F' f * F' g)
  (hcancel : ∀ (g : H.positiveFunctions) (a b : M), a * F g = b * F g → a = b)
  (hchar : ∀ v, F (H.character v) = F' (H.character v))
include hadd hadd' hmul hmul' hcancel hchar

/-- Two maps `Q₊(H) → M` preserving `+` and `×` (the first cancellable at its values) that agree
at the characters `X^v` agree everywhere: a positive function is `a / b` with `a, b` sums of
monomials `c X^v`, `c ∈ ℚ_{>0}`, and `c = m / n` with `m, n` sums of `1 = X^0`. -/
theorem eq_of_character (f : H.positiveFunctions) : F f = F' f := by
  classical
  let G : (torusScheme ℚ H.Λ).functionField → Prop :=
    fun x => ∀ hx : x ∈ H.positiveFunctions, F ⟨x, hx⟩ = F' ⟨x, hx⟩
  have gadd : ∀ x y, x ∈ H.positiveFunctions → y ∈ H.positiveFunctions → G x → G y →
      G (x + y) := by
    intro x y hx hy gx gy hxy
    rw [hadd ⟨x, hx⟩ ⟨y, hy⟩ ⟨x + y, hxy⟩ rfl, hadd' ⟨x, hx⟩ ⟨y, hy⟩ ⟨x + y, hxy⟩ rfl, gx hx,
      gy hy]
  have gmul : ∀ x y, x ∈ H.positiveFunctions → y ∈ H.positiveFunctions → G x → G y →
      G (x * y) := by
    intro x y hx hy gx gy hxy
    rw [hmul ⟨x, hx⟩ ⟨y, hy⟩ ⟨x * y, hxy⟩ rfl, hmul' ⟨x, hx⟩ ⟨y, hy⟩ ⟨x * y, hxy⟩ rfl, gx hx,
      gy hy]
  have gdiv : ∀ x y, y ∈ H.positiveFunctions → G (x * y) → G y → G x := by
    intro x y hy gxy gy hx
    have hxy := latticeTorus.mul_mem_positiveRationalFunctions hx hy
    refine hcancel ⟨y, hy⟩ _ _ ?_
    rw [← hmul ⟨x, hx⟩ ⟨y, hy⟩ ⟨x * y, hxy⟩ rfl, gxy hxy,
      hmul' ⟨x, hx⟩ ⟨y, hy⟩ ⟨x * y, hxy⟩ rfl, gy hy]
  have gchar : ∀ v, G (algebraMap (AddMonoidAlgebra ℚ H.Λ) _ (.single v 1)) := by
    intro v hx
    rw [show (⟨_, hx⟩ : H.positiveFunctions) = H.character v from Subtype.ext rfl]
    exact hchar v
  have gnat : ∀ n : ℕ, G (algebraMap (AddMonoidAlgebra ℚ H.Λ) _ (.single 0 ((n : ℚ) + 1))) := by
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero, zero_add]
      exact gchar 0
    | succ n ih =>
      have e : (AddMonoidAlgebra.single (0 : H.Λ) (((n + 1 : ℕ) : ℚ) + 1)) =
          .single 0 ((n : ℚ) + 1) + .single 0 1 := by
        rw [← AddMonoidAlgebra.single_add]
        congr 1
        push_cast
        ring
      rw [e, map_add]
      exact gadd _ _ (single_mem 0 (by positivity)) (single_mem 0 one_pos) ih (gchar 0)
  have gconst : ∀ q : ℚ, 0 < q → G (algebraMap (AddMonoidAlgebra ℚ H.Λ) _ (.single 0 q)) := by
    intro q hq
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (q.den : ℚ) = n + 1 :=
      ⟨q.den - 1, by rw [← Nat.cast_add_one, Nat.sub_add_cancel q.den_pos]⟩
    have hnum := Rat.num_pos.mpr hq
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (q.num : ℚ) = m + 1 :=
      ⟨q.num.toNat - 1, by exact_mod_cast (show q.num = ((q.num.toNat - 1 : ℕ) : ℤ) + 1 by omega)⟩
    have e : q * ((n : ℚ) + 1) = (m : ℚ) + 1 := by rw [← hn, ← hm, Rat.mul_den_eq_num]
    refine gdiv _ _ (single_mem 0 (by positivity : (0 : ℚ) < n + 1)) ?_ (gnat n)
    rw [← map_mul, AddMonoidAlgebra.single_mul_single, add_zero, e]
    exact gnat m
  have gmono : ∀ (v : H.Λ) (c : ℚ), 0 < c →
      G (algebraMap (AddMonoidAlgebra ℚ H.Λ) _ (.single v c)) := by
    intro v c hc
    rw [show (AddMonoidAlgebra.single v c : AddMonoidAlgebra ℚ H.Λ) =
        .single 0 c * .single v 1 by rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one],
      map_mul]
    exact gmul _ _ (single_mem 0 hc) (single_mem v one_pos) (gconst c hc) (gchar v)
  have gpoly : ∀ a : AddMonoidAlgebra ℚ H.Λ, (∀ v, 0 ≤ a.coeff v) → a = 0 ∨
      (algebraMap (AddMonoidAlgebra ℚ H.Λ) (torusScheme ℚ H.Λ).functionField a ∈
        H.positiveFunctions ∧ G (algebraMap (AddMonoidAlgebra ℚ H.Λ) _ a)) := by
    intro a
    induction a using AddMonoidAlgebra.induction with
    | zero => exact fun _ => .inl rfl
    | single_add m r x hm hr ih =>
      intro hpos
      have hxm : x.coeff m = 0 := Finsupp.notMem_support_iff.mp hm
      have hr' : 0 < r := by
        have := hpos m
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
          Finsupp.single_eq_same, hxm, add_zero] at this
        exact lt_of_le_of_ne this (Ne.symm hr)
      have hx : ∀ v, 0 ≤ x.coeff v := fun v => by
        by_cases hv : v = m
        · rw [hv, hxm]
        · have := hpos v
          rwa [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
            Finsupp.single_eq_of_ne hv, zero_add] at this
      right
      rw [map_add]
      rcases ih hx with rfl | ⟨hxQ, gx⟩
      · rw [map_zero, add_zero]
        exact ⟨single_mem m hr', gmono m r hr'⟩
      · refine ⟨?_, gadd _ _ (single_mem m hr') hxQ (gmono m r hr') gx⟩
        rw [← map_add]
        refine algebraMap_mem ?_ fun v => ?_
        · intro h0
          have hx0 : x ≠ 0 := by
            rintro rfl
            exact latticeTorus.ne_zero_of_mem_positiveRationalFunctions hxQ (map_zero _)
          have := congrArg (fun y : AddMonoidAlgebra ℚ H.Λ => y.coeff m) h0
          simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
            Finsupp.single_eq_same, hxm, add_zero, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
            Pi.zero_apply] at this
          exact hr this
        · have h1 := hpos v
          rwa [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at h1 ⊢
  obtain ⟨x, hx⟩ := f
  obtain ⟨a, b, ha, hb, ha', hb', h⟩ := id hx
  have gb := ((gpoly b hb').resolve_left hb)
  have ga := ((gpoly a ha').resolve_left ha).2
  have gab : G (x * algebraMap (AddMonoidAlgebra ℚ H.Λ) _ b) := by
    rw [h]
    exact ga
  exact gdiv x _ gb.1 gab gb.2 hx

end Ext

section OfRingHom

variable {H₁ H₂ : PositiveTorus}
  (θ : AddMonoidAlgebra ℚ H₂.Λ →+* (torusScheme ℚ H₁.Λ).functionField)

/-- `θ(a) / θ(b)` for the chosen representation `g = a / b`. -/
def ofRingHomValue (g : H₂.positiveFunctions) : (torusScheme ℚ H₁.Λ).functionField :=
  θ g.2.choose / θ g.2.choose_spec.choose

variable {θ} (hθ : ∀ v, θ (.single v 1) ∈ H₁.positiveFunctions)
include hθ

theorem ofRingHom_mem {a : AddMonoidAlgebra ℚ H₂.Λ} (ha : a ≠ 0) (ha' : ∀ v, 0 ≤ a.coeff v) :
    θ a ∈ H₁.positiveFunctions :=
  latticeTorus.map_mem_positiveRationalFunctions θ hθ ha ha'

theorem ofRingHom_ne_zero {b : AddMonoidAlgebra ℚ H₂.Λ} (hb : b ≠ 0) (hb' : ∀ v, 0 ≤ b.coeff v) :
    θ b ≠ 0 :=
  latticeTorus.ne_zero_of_mem_positiveRationalFunctions (ofRingHom_mem hθ hb hb')

omit hθ in
/-- Two representations `g = a₀ / b₀ = a / b` give `θ(a₀) / θ(b₀) = θ(a) / θ(b)`. -/
theorem ofRingHom_div_eq_div (g : (torusScheme ℚ H₂.Λ).functionField)
    {a₀ b₀ a b : AddMonoidAlgebra ℚ H₂.Λ} (hb₀ : θ b₀ ≠ 0) (hb : θ b ≠ 0)
    (h₀ : g * algebraMap _ _ b₀ = algebraMap _ _ a₀) (h : g * algebraMap _ _ b = algebraMap _ _ a) :
    θ a₀ / θ b₀ = θ a / θ b := by
  have e : a₀ * b = a * b₀ := by
    apply IsFractionRing.injective (AddMonoidAlgebra ℚ H₂.Λ) (torusScheme ℚ H₂.Λ).functionField
    rw [map_mul, map_mul, ← h₀, ← h]
    ring
  rw [div_eq_div_iff hb₀ hb, ← map_mul, ← map_mul, e]

/-- Well defined on `Q₊`: `θ(a) / θ(b)` does not depend on the representation `g = a / b`. -/
theorem ofRingHomValue_eq (g : H₂.positiveFunctions) {a b : AddMonoidAlgebra ℚ H₂.Λ}
    (hb : θ b ≠ 0)
    (h : (g : (torusScheme ℚ H₂.Λ).functionField) * algebraMap _ _ b = algebraMap _ _ a) :
    ofRingHomValue θ g = θ a / θ b := by
  obtain ⟨-, hb₀, -, hb₀', h₀⟩ := g.2.choose_spec.choose_spec
  exact ofRingHom_div_eq_div _ (ofRingHom_ne_zero hθ hb₀ hb₀') hb h₀ h

/-- The morphism of `Pos` of a ring map `θ : ℚ[Λ₂] → ℚ(Λ₁)` sending characters to positive
functions: `a / b ↦ θ(a) / θ(b)`. -/
def positiveMapOfRingHom : PositiveMap H₁ H₂ where
  pullback g := ⟨ofRingHomValue θ g, by
    obtain ⟨ha, hb, ha', hb', -⟩ := g.2.choose_spec.choose_spec
    rw [ofRingHomValue, div_eq_mul_inv]
    exact latticeTorus.mul_mem_positiveRationalFunctions (ofRingHom_mem hθ ha ha')
      (latticeTorus.inv_mem_positiveRationalFunctions (ofRingHom_mem hθ hb hb'))⟩
  map_add' g₁ g₂ g e := by
    obtain ⟨a₁, b₁, -, hb₁, -, hb₁', h₁⟩ := g₁.2
    obtain ⟨a₂, b₂, -, hb₂, -, hb₂', h₂⟩ := g₂.2
    have n₁ := ofRingHom_ne_zero hθ hb₁ hb₁'
    have n₂ := ofRingHom_ne_zero hθ hb₂ hb₂'
    change ofRingHomValue θ g = ofRingHomValue θ g₁ + ofRingHomValue θ g₂
    rw [ofRingHomValue_eq hθ g (a := a₁ * b₂ + a₂ * b₁) (b := b₁ * b₂)
        (by rw [map_mul]; exact mul_ne_zero n₁ n₂)
        (by rw [e, map_add, map_mul, map_mul, map_mul, ← h₁, ← h₂]; ring),
      ofRingHomValue_eq hθ g₁ n₁ h₁, ofRingHomValue_eq hθ g₂ n₂ h₂, map_add, map_mul, map_mul,
      map_mul, div_add_div _ _ n₁ n₂]
    ring
  map_mul' g₁ g₂ g e := by
    obtain ⟨a₁, b₁, -, hb₁, -, hb₁', h₁⟩ := g₁.2
    obtain ⟨a₂, b₂, -, hb₂, -, hb₂', h₂⟩ := g₂.2
    have n₁ := ofRingHom_ne_zero hθ hb₁ hb₁'
    have n₂ := ofRingHom_ne_zero hθ hb₂ hb₂'
    change ofRingHomValue θ g = ofRingHomValue θ g₁ * ofRingHomValue θ g₂
    rw [ofRingHomValue_eq hθ g (a := a₁ * a₂) (b := b₁ * b₂)
        (by rw [map_mul]; exact mul_ne_zero n₁ n₂)
        (by rw [e, map_mul, map_mul, mul_mul_mul_comm, h₁, h₂]),
      ofRingHomValue_eq hθ g₁ n₁ h₁, ofRingHomValue_eq hθ g₂ n₂ h₂, map_mul, map_mul,
      div_mul_div_comm]

end OfRingHom

end CharacterExt


namespace CharacterExt

theorem withZero_right_distrib {P : Type w} [ClusterAlgebra.CoefficientSemifield P]
    (a b c : WithZero P) : (a + b) * c = a * c + b * c := by
  induction c using WithZero.recZeroCoe with
  | zero => rw [mul_zero, mul_zero, mul_zero, add_zero]
  | coe c =>
    induction a using WithZero.recZeroCoe with
    | zero => rw [zero_mul, zero_add, zero_add]
    | coe a =>
      induction b using WithZero.recZeroCoe with
      | zero => rw [zero_mul, add_zero, add_zero]
      | coe b =>
        rw [← WithZero.coe_add, ← WithZero.coe_mul, ← WithZero.coe_mul, ← WithZero.coe_mul,
          ← WithZero.coe_add, ClusterAlgebra.CoefficientSemifield.add_mul]

/-- `P ∪ {0}`, a commutative semiring, for a semifield `P` without zero. -/
@[reducible] def withZeroCommSemiring {P : Type w} [ClusterAlgebra.CoefficientSemifield P] :
    CommSemiring (WithZero P) :=
  { (inferInstance : AddCommMonoid (WithZero P)),
    (inferInstance : CommMonoidWithZero (WithZero P)) with
    left_distrib := fun a b c => by
      rw [mul_comm a, withZero_right_distrib, mul_comm b, mul_comm c]
    right_distrib := withZero_right_distrib }

attribute [local instance] withZeroCommSemiring

variable {P : Type w} [ClusterAlgebra.CoefficientSemifield P]

theorem withZero_div_add_div (a c : WithZero P) {b d : WithZero P} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b + c / d = (a * d + b * c) / (b * d) := by
  rw [eq_div_iff (mul_ne_zero hb hd), add_mul,
    show a / b * (b * d) = a * d by rw [← mul_assoc, div_mul_cancel₀ a hb],
    show c / d * (b * d) = b * c by rw [mul_comm b, ← mul_assoc, div_mul_cancel₀ c hd, mul_comm]]

theorem withZero_add_ne_zero {x : WithZero P} (y : WithZero P) (hx : x ≠ 0) : x + y ≠ 0 := by
  induction x using WithZero.recZeroCoe with
  | zero => exact absurd rfl hx
  | coe a =>
    induction y using WithZero.recZeroCoe with
    | zero => rw [add_zero]; exact WithZero.coe_ne_zero
    | coe b => rw [← WithZero.coe_add]; exact WithZero.coe_ne_zero

theorem withZero_natCast_ne_zero {n : ℕ} (hn : n ≠ 0) : (n : WithZero P) ≠ 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [Nat.cast_succ, add_comm]
  exact withZero_add_ne_zero _ one_ne_zero

variable {Λ : Type} [AddCommGroup Λ]

/-- Evaluation `ℕ[Λ] → P ∪ {0}`, `X^v ↦ φ(v)`. -/
def evalNat (φ : Multiplicative Λ →* P) : AddMonoidAlgebra ℕ Λ →+* WithZero P :=
  AddMonoidAlgebra.liftNCRingHom (Nat.castRingHom (WithZero P))
    { toFun := fun x => ((φ x : P) : WithZero P)
      map_one' := by rw [map_one]; rfl
      map_mul' := fun x y => by rw [map_mul]; rfl }
    (fun _ _ => Commute.all _ _)

theorem evalNat_single (φ : Multiplicative Λ →* P) (v : Λ) :
    evalNat φ (.single v 1) = ((φ (Multiplicative.ofAdd v) : P) : WithZero P) := by
  rw [evalNat, AddMonoidAlgebra.liftNCRingHom_single, map_one, one_mul]
  rfl

theorem evalNat_ne_zero (φ : Multiplicative Λ →* P) {a : AddMonoidAlgebra ℕ Λ} (ha : a ≠ 0) :
    evalNat φ a ≠ 0 := by
  classical
  induction a using AddMonoidAlgebra.induction with
  | zero => exact absurd rfl ha
  | single_add m r x hm hr ih =>
    rw [map_add]
    refine withZero_add_ne_zero _ ?_
    rw [evalNat, AddMonoidAlgebra.liftNCRingHom_single]
    exact mul_ne_zero (withZero_natCast_ne_zero hr) WithZero.coe_ne_zero

/-- Clearing denominators: `D a` has natural coefficients for some `D > 0`. -/
theorem exists_nat_mul (a : AddMonoidAlgebra ℚ Λ) (ha : ∀ v, 0 ≤ a.coeff v) :
    ∃ (D : ℕ) (a' : AddMonoidAlgebra ℕ Λ), 0 < D ∧
      AddMonoidAlgebra.mapRingHom Λ (Nat.castRingHom ℚ) a' = .single 0 (D : ℚ) * a := by
  classical
  induction a using AddMonoidAlgebra.induction with
  | zero => exact ⟨1, 0, one_pos, by rw [map_zero, mul_zero]⟩
  | single_add m r x hm hr ih =>
    have hxm : x.coeff m = 0 := Finsupp.notMem_support_iff.mp hm
    have hr' : 0 ≤ r := by
      have := ha m
      rwa [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_same, hxm, add_zero] at this
    have hx : ∀ v, 0 ≤ x.coeff v := fun v => by
      by_cases hv : v = m
      · rw [hv, hxm]
      · have := ha v
        rwa [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
          Finsupp.single_eq_of_ne hv, zero_add] at this
    obtain ⟨D, x', hD, hx'⟩ := ih hx
    have h1 : (r.num.toNat : ℚ) = r.num := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hr')
    have e1 : ((r.num.toNat * D : ℕ) : ℚ) = ((r.den * D : ℕ) : ℚ) * r := by
      rw [Nat.cast_mul, Nat.cast_mul, h1, ← Rat.mul_den_eq_num]
      ring
    refine ⟨r.den * D, .single m (r.num.toNat * D) + r.den • x', by positivity, ?_⟩
    ext v
    have hv := congrArg (fun y : AddMonoidAlgebra ℚ Λ => y.coeff v) hx'
    simp only [AddMonoidAlgebra.coeff_mapRingHom, AddMonoidAlgebra.coeff_single_zero_mul,
      Nat.coe_castRingHom] at hv
    simp only [AddMonoidAlgebra.coeff_mapRingHom, AddMonoidAlgebra.coeff_single_zero_mul,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Nat.coe_castRingHom, map_add, AddMonoidAlgebra.coeff_smul_apply,
      smul_eq_mul, Nat.cast_mul, hv]
    split_ifs with h
    · subst h
      rw [hxm, ← Nat.cast_mul, e1]
      push_cast
      ring
    · push_cast
      ring

section PointOfHom

variable (H : PositiveTorus)

/-- `ℕ[Λ] → ℚ[Λ] → ℚ(Λ)`. -/
abbrev natMap : AddMonoidAlgebra ℕ H.Λ →+* (torusScheme ℚ H.Λ).functionField :=
  (algebraMap (AddMonoidAlgebra ℚ H.Λ) _).comp
    (AddMonoidAlgebra.mapRingHom H.Λ (Nat.castRingHom ℚ))

theorem natMap_injective : Function.Injective (natMap H) :=
  (IsFractionRing.injective (AddMonoidAlgebra ℚ H.Λ) _).comp
    (AddMonoidAlgebra.map_injective _ Nat.cast_injective)

theorem natMap_single (v : H.Λ) (n : ℕ) :
    natMap H (.single v n) = algebraMap (AddMonoidAlgebra ℚ H.Λ) _ (.single v (n : ℚ)) := by
  rw [RingHom.comp_apply, AddMonoidAlgebra.coe_mapRingHom, AddMonoidAlgebra.map_single]
  rfl

/-- A positive function is `a / b` with `a, b ≠ 0` Laurent polynomials with natural
coefficients. -/
theorem natRep (f : H.positiveFunctions) :
    ∃ a b : AddMonoidAlgebra ℕ H.Λ, a ≠ 0 ∧ b ≠ 0 ∧
      (f : (torusScheme ℚ H.Λ).functionField) * natMap H b = natMap H a := by
  obtain ⟨a, b, ha, hb, ha', hb', h⟩ := f.2
  obtain ⟨Da, a', hDa, ea⟩ := exists_nat_mul a ha'
  obtain ⟨Db, b', hDb, eb⟩ := exists_nat_mul b hb'
  have hinj :=
    IsFractionRing.injective (AddMonoidAlgebra ℚ H.Λ) (torusScheme ℚ H.Λ).functionField
  have hc : ∀ n : ℕ, 0 < n →
      algebraMap (AddMonoidAlgebra ℚ H.Λ) (torusScheme ℚ H.Λ).functionField
        (.single 0 (n : ℚ)) ≠ 0 := fun n hn =>
    (map_ne_zero_iff _ hinj).mpr
      (AddMonoidAlgebra.single_ne_zero.mpr (by exact_mod_cast hn.ne'))
  have hA : natMap H (a' * AddMonoidAlgebra.single (0 : H.Λ) Db) =
      algebraMap (AddMonoidAlgebra ℚ H.Λ) (torusScheme ℚ H.Λ).functionField
          (AddMonoidAlgebra.single (0 : H.Λ) (Da : ℚ)) *
        algebraMap (AddMonoidAlgebra ℚ H.Λ) (torusScheme ℚ H.Λ).functionField a *
        algebraMap (AddMonoidAlgebra ℚ H.Λ) (torusScheme ℚ H.Λ).functionField
          (AddMonoidAlgebra.single (0 : H.Λ) (Db : ℚ)) := by
    rw [map_mul, natMap_single, RingHom.comp_apply, ea, map_mul]
  have hB : natMap H (b' * AddMonoidAlgebra.single (0 : H.Λ) Da) =
      algebraMap (AddMonoidAlgebra ℚ H.Λ) (torusScheme ℚ H.Λ).functionField
          (AddMonoidAlgebra.single (0 : H.Λ) (Db : ℚ)) *
        algebraMap (AddMonoidAlgebra ℚ H.Λ) (torusScheme ℚ H.Λ).functionField b *
        algebraMap (AddMonoidAlgebra ℚ H.Λ) (torusScheme ℚ H.Λ).functionField
          (AddMonoidAlgebra.single (0 : H.Λ) (Da : ℚ)) := by
    rw [map_mul, natMap_single, RingHom.comp_apply, eb, map_mul]
  have hb0 : algebraMap (AddMonoidAlgebra ℚ H.Λ) (torusScheme ℚ H.Λ).functionField b ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr hb
  have ha0 : algebraMap (AddMonoidAlgebra ℚ H.Λ) (torusScheme ℚ H.Λ).functionField a ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr ha
  refine ⟨a' * AddMonoidAlgebra.single (0 : H.Λ) Db, b' * AddMonoidAlgebra.single (0 : H.Λ) Da,
    fun h0 => ?_, fun h0 => ?_, ?_⟩
  · have := hA
    rw [h0, map_zero] at this
    exact mul_ne_zero (mul_ne_zero (hc Da hDa) ha0) (hc Db hDb) this.symm
  · have := hB
    rw [h0, map_zero] at this
    exact mul_ne_zero (mul_ne_zero (hc Db hDb) hb0) (hc Da hDa) this.symm
  · rw [hA, hB, ← h]
    ring

variable (φ : Multiplicative H.Λ →* P)

/-- `φ(a) / φ(b)` for the chosen representation `f = a / b`. -/
def pointValue (f : H.positiveFunctions) : WithZero P :=
  evalNat φ (natRep H f).choose / evalNat φ (natRep H f).choose_spec.choose

theorem pointValue_div_eq_div (g : (torusScheme ℚ H.Λ).functionField)
    {a₀ b₀ a b : AddMonoidAlgebra ℕ H.Λ} (hb₀ : b₀ ≠ 0) (hb : b ≠ 0)
    (h₀ : g * natMap H b₀ = natMap H a₀) (h : g * natMap H b = natMap H a) :
    evalNat φ a₀ / evalNat φ b₀ = evalNat φ a / evalNat φ b := by
  have e : a₀ * b = a * b₀ := by
    apply natMap_injective H
    rw [map_mul, map_mul, ← h₀, ← h]
    ring
  rw [div_eq_div_iff (evalNat_ne_zero φ hb₀) (evalNat_ne_zero φ hb), ← map_mul, ← map_mul, e]

theorem pointValue_eq (f : H.positiveFunctions) {a b : AddMonoidAlgebra ℕ H.Λ} (hb : b ≠ 0)
    (h : (f : (torusScheme ℚ H.Λ).functionField) * natMap H b = natMap H a) :
    pointValue H φ f = evalNat φ a / evalNat φ b := by
  obtain ⟨-, hb₀, h₀⟩ := (natRep H f).choose_spec.choose_spec
  exact pointValue_div_eq_div H φ _ hb₀ hb h₀ h

theorem pointValue_ne_zero (f : H.positiveFunctions) : pointValue H φ f ≠ 0 := by
  obtain ⟨ha₀, hb₀, -⟩ := (natRep H f).choose_spec.choose_spec
  exact div_ne_zero (evalNat_ne_zero φ ha₀) (evalNat_ne_zero φ hb₀)

/-- The point of `H(P)` with values `φ(v)` at the characters: `a / b ↦ φ(a) / φ(b)`. -/
def pointOfHom : H.Point P where
  toFun f := WithZero.unzero (pointValue_ne_zero H φ f)
  map_add' f g h e := by
    obtain ⟨a₁, b₁, -, hb₁, h₁⟩ := natRep H f
    obtain ⟨a₂, b₂, -, hb₂, h₂⟩ := natRep H g
    rw [← WithZero.coe_inj, WithZero.coe_add, WithZero.coe_unzero, WithZero.coe_unzero,
      WithZero.coe_unzero, pointValue_eq H φ h (a := a₁ * b₂ + a₂ * b₁) (b := b₁ * b₂)
        (mul_ne_zero hb₁ hb₂)
        (by rw [e, map_add, map_mul, map_mul, map_mul, ← h₁, ← h₂]; ring),
      pointValue_eq H φ f hb₁ h₁, pointValue_eq H φ g hb₂ h₂, map_add, map_mul, map_mul, map_mul,
      withZero_div_add_div _ _ (evalNat_ne_zero φ hb₁) (evalNat_ne_zero φ hb₂)]
    congr 1
    ring
  map_mul' f g h e := by
    obtain ⟨a₁, b₁, -, hb₁, h₁⟩ := natRep H f
    obtain ⟨a₂, b₂, -, hb₂, h₂⟩ := natRep H g
    rw [← WithZero.coe_inj, WithZero.coe_mul, WithZero.coe_unzero, WithZero.coe_unzero,
      WithZero.coe_unzero, pointValue_eq H φ h (a := a₁ * a₂) (b := b₁ * b₂)
        (mul_ne_zero hb₁ hb₂)
        (by rw [e, map_mul, map_mul, mul_mul_mul_comm, h₁, h₂]),
      pointValue_eq H φ f hb₁ h₁, pointValue_eq H φ g hb₂ h₂, map_mul, map_mul, div_mul_div_comm]

theorem pointOfHom_character (v : H.Λ) :
    (pointOfHom H φ).toFun (H.character v) = φ (Multiplicative.ofAdd v) := by
  change WithZero.unzero (pointValue_ne_zero H φ _) = _
  rw [← WithZero.coe_inj, WithZero.coe_unzero,
    pointValue_eq H φ _ (a := .single v 1) (b := 1) one_ne_zero
      (by rw [map_one, mul_one, ← Nat.cast_one, natMap_single, Nat.cast_one]; rfl),
    map_one, div_one, evalNat_single]

end PointOfHom

end CharacterExt

/-- A morphism `ψ : H₁ ⇢ H₂` of `Pos` is the same as its values `ψ^* X^v` at the characters: every
`g : Λ₂ → Q₊(H₁)` with `g(v + w) = g(v) g(w)` is `v ↦ ψ^* X^v` for exactly one `ψ` (a positive
rational map is substitution of positive functions for the coordinates).
Catalogue: qt-def-positive-space. -/
theorem PositiveMap.existsUnique_character {H₁ H₂ : PositiveTorus}
    (g : H₂.Λ → H₁.positiveFunctions)
    (hg : ∀ v w, (g (v + w) : (torusScheme ℚ H₁.Λ).functionField) = g v * g w) :
    ∃! ψ : PositiveMap H₁ H₂, ∀ v, ψ.pullback (H₂.character v) = g v := by
  have h0 : (g 0 : (torusScheme ℚ H₁.Λ).functionField) = 1 := by
    have e := hg 0 0
    rw [add_zero] at e
    exact mul_left_cancel₀ (latticeTorus.ne_zero_of_mem_positiveRationalFunctions (g 0).2)
      (e.symm.trans (mul_one _).symm)
  let γ : Multiplicative H₂.Λ →* (torusScheme ℚ H₁.Λ).functionField :=
    { toFun := fun x => (g x.toAdd : (torusScheme ℚ H₁.Λ).functionField)
      map_one' := h0
      map_mul' := fun x y => hg x.toAdd y.toAdd }
  let θ : AddMonoidAlgebra ℚ H₂.Λ →+* (torusScheme ℚ H₁.Λ).functionField :=
    AddMonoidAlgebra.liftNCRingHom
      ((algebraMap (AddMonoidAlgebra ℚ H₁.Λ) _).comp AddMonoidAlgebra.singleZeroRingHom) γ
      (fun _ _ => Commute.all _ _)
  have hθ1 : ∀ v, θ (.single v 1) = (g v : (torusScheme ℚ H₁.Λ).functionField) := fun v => by
    rw [AddMonoidAlgebra.liftNCRingHom_single, map_one, one_mul]
    rfl
  have hθ : ∀ v, θ (.single v 1) ∈ H₁.positiveFunctions := fun v => by
    rw [hθ1]
    exact (g v).2
  have hval : ∀ v, ((CharacterExt.positiveMapOfRingHom hθ).pullback (H₂.character v) :
      (torusScheme ℚ H₁.Λ).functionField) = g v := fun v => by
    change CharacterExt.ofRingHomValue θ _ = _
    rw [CharacterExt.ofRingHomValue_eq hθ _ (a := .single v 1) (b := 1)
      (by rw [map_one]; exact one_ne_zero) (by rw [map_one, mul_one]; rfl), map_one, div_one, hθ1]
  refine ⟨CharacterExt.positiveMapOfRingHom hθ, fun v => Subtype.ext (hval v), fun ψ hψ => ?_⟩
  refine PositiveMap.ext (funext fun f => Subtype.ext ?_)
  refine CharacterExt.eq_of_character
    (fun f => (ψ.pullback f : (torusScheme ℚ H₁.Λ).functionField))
    (fun f => ((CharacterExt.positiveMapOfRingHom hθ).pullback f :
      (torusScheme ℚ H₁.Λ).functionField))
    ψ.map_add' (CharacterExt.positiveMapOfRingHom hθ).map_add' ψ.map_mul'
    (CharacterExt.positiveMapOfRingHom hθ).map_mul' ?_ ?_ f
  · intro g' a b e
    exact mul_right_cancel₀
      (latticeTorus.ne_zero_of_mem_positiveRationalFunctions (ψ.pullback g').2) e
  · intro v
    rw [hψ v, hval v]

/-- A morphism of `Pos` need not be dominant: the constant map `𝔾_m ⇢ 𝔾_m`, `t ↦ 1`, is positive.
Its pullback `f ↦ f(1)` sends every character `x^v` to the constant `1 = x^0`, so it is not
injective on positive functions.
Catalogue: qt-def-positive-space. -/
theorem exists_positiveMap_pullback_character_eq_one :
    ∃ ψ : PositiveMap gm gm, ∀ v : ℤ, ψ.pullback (gm.character v) = gm.character 0 := by
  have h0 : ((gm.character 0 : gm.positiveFunctions) : (torusScheme ℚ gm.Λ).functionField) = 1 := by
    change algebraMap (AddMonoidAlgebra ℚ gm.Λ) _ (AddMonoidAlgebra.single 0 1) = 1
    rw [← AddMonoidAlgebra.one_def, map_one]
  obtain ⟨ψ, hψ, -⟩ := PositiveMap.existsUnique_character (H₁ := gm) (H₂ := gm)
    (fun _ => gm.character 0) (fun _ _ => by rw [h0, mul_one])
  exact ⟨ψ, hψ⟩

/-- A map of positive functions that preserves products alone is no morphism of `Pos`: squaring
`f ↦ f²` on the positive functions of `𝔾_m` is multiplicative, but it is the pullback of no
positive map, since `(1 + 1)² ≠ 1² + 1²`.
Catalogue: qt-def-positive-space. -/
theorem not_exists_positiveMap_pullback_eq_sq :
    ¬ ∃ ψ : PositiveMap gm gm, ∀ f : gm.positiveFunctions,
      (ψ.pullback f : (torusScheme ℚ gm.Λ).functionField) = f * f := by
  rintro ⟨ψ, hψ⟩
  let c : ℚ → (torusScheme ℚ gm.Λ).functionField := fun r =>
    algebraMap (AddMonoidAlgebra ℚ gm.Λ) _ (AddMonoidAlgebra.single 0 r)
  have hc : ∀ r : ℚ, 0 < r → c r ∈ gm.positiveFunctions := fun r hr =>
    CharacterExt.single_mem (H := gm) 0 hr
  have hadd : ∀ r s : ℚ, c (r + s) = c r + c s := fun r s => by
    change algebraMap _ _ _ = algebraMap _ _ _ + algebraMap _ _ _
    rw [AddMonoidAlgebra.single_add, map_add]
  have hmul : ∀ r s : ℚ, c (r * s) = c r * c s := fun r s => by
    change algebraMap _ _ _ = algebraMap _ _ _ * algebraMap _ _ _
    rw [← map_mul, AddMonoidAlgebra.single_mul_single, add_zero]
  have e := ψ.map_add' ⟨c 1, hc 1 one_pos⟩ ⟨c 1, hc 1 one_pos⟩ ⟨c 2, hc 2 two_pos⟩
    (by rw [← hadd, one_add_one_eq_two])
  rw [hψ, hψ, ← hmul, ← hmul, ← hadd] at e
  have e' := congrArg (fun p : AddMonoidAlgebra ℚ gm.Λ => p.coeff 0)
    (IsFractionRing.injective (AddMonoidAlgebra ℚ gm.Λ) (torusScheme ℚ gm.Λ).functionField e)
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at e'
  norm_num at e'

/-- A point of `H(P)`, a map `Q₊(H) → P` preserving `+` and `×`, is the same as its values at the
characters `X^v`, a homomorphism `Λ → P`: for every `φ` exactly one point has `l(X^v) = φ(v)`
(so `H.Point P` is in bijection with `Hom(Λ, P)` by restriction to characters; the printed
`X_*(H) ⊗ P = Hom(Λ, P)` is not proved here, and the group structure is not carried).
Catalogue: qt-def-p-points-x-p-of-a-positive-space. -/
theorem PositiveTorus.Point.existsUnique_character (H : PositiveTorus) (P : Type w)
    [ClusterAlgebra.CoefficientSemifield P] (φ : Multiplicative H.Λ →* P) :
    ∃! l : H.Point P, ∀ v : H.Λ, l.toFun (H.character v) = φ (Multiplicative.ofAdd v) := by
  refine ⟨CharacterExt.pointOfHom H φ, CharacterExt.pointOfHom_character H φ, fun l hl => ?_⟩
  refine AlgebraicGeometry.PositiveTorus.Point.ext (funext (CharacterExt.eq_of_character
    l.toFun (CharacterExt.pointOfHom H φ).toFun l.map_add' (CharacterExt.pointOfHom H φ).map_add'
    l.map_mul' (CharacterExt.pointOfHom H φ).map_mul' (fun _ _ _ e => mul_right_cancel e)
    (fun v => ?_)))
  rw [hl v, CharacterExt.pointOfHom_character]

/-- The values of a point at the characters, an additive map `Λ → (P, ·)`. -/
def CharacterExt.characterHom {H : PositiveTorus} {P : Type w}
    [ClusterAlgebra.CoefficientSemifield P] (l : H.Point P) : H.Λ →+ Additive P where
  toFun v := Additive.ofMul (l.toFun (H.character v))
  map_zero' := by
    have e := point_toFun_character_add H l 0 0
    rw [add_zero] at e
    exact congrArg Additive.ofMul (mul_eq_left.mp e.symm)
  map_add' v w := congrArg Additive.ofMul (point_toFun_character_add H l v w)

/-- `P`-points of `𝔾_mⁿ` in coordinates: for every `x ∈ Pⁿ` exactly one point takes the value
`x j` at the coordinate `X^{e_j}`, so `(𝔾_mⁿ)(P) = Pⁿ`.
Catalogue: qt-def-p-points-x-p-of-a-positive-space. -/
theorem PositiveTorus.standard_existsUnique_coordinates (n : ℕ) (P : Type w)
    [ClusterAlgebra.CoefficientSemifield P] :
    ∀ x : Fin n → P, ∃! l : (PositiveTorus.standard n).Point P,
      ∀ j, l.toFun ((PositiveTorus.standard n).character (Finsupp.single j 1)) = x j := by
  intro x
  let A : (Fin n →₀ ℤ) →+ Additive P :=
    Finsupp.liftAddHom fun j => zmultiplesHom (Additive P) (Additive.ofMul (x j))
  have hA : ∀ j, A (Finsupp.single j 1) = Additive.ofMul (x j) := fun j => by
    simp only [A, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_zsmul]
  let φ : Multiplicative (Fin n →₀ ℤ) →* P :=
    { toFun := fun v => Additive.toMul (A v.toAdd)
      map_one' := by
        change Additive.toMul (A 0) = 1
        rw [map_zero]
        rfl
      map_mul' := fun v w => by
        change Additive.toMul (A (v.toAdd + w.toAdd)) = _
        rw [map_add]
        rfl }
  obtain ⟨l, hl, -⟩ :=
    PositiveTorus.Point.existsUnique_character (PositiveTorus.standard n) P φ
  have hlj : ∀ j, l.toFun ((PositiveTorus.standard n).character (Finsupp.single j 1)) = x j :=
    fun j => (hl _).trans (congrArg Additive.toMul (hA j))
  refine ⟨l, hlj, fun l' hl' => ?_⟩
  have key : CharacterExt.characterHom l' = CharacterExt.characterHom l :=
    Finsupp.addHom_ext' fun j => AddMonoidHom.ext_int (by
      change Additive.ofMul (l'.toFun ((PositiveTorus.standard n).character
          (Finsupp.single j 1))) =
        Additive.ofMul (l.toFun ((PositiveTorus.standard n).character (Finsupp.single j 1)))
      rw [hl' j, hlj j])
  refine AlgebraicGeometry.PositiveTorus.Point.ext (funext (CharacterExt.eq_of_character
    l'.toFun l.toFun l'.map_add' l.map_add' l'.map_mul' l.map_mul'
    (fun _ _ _ e => mul_right_cancel e) (fun v => ?_)))
  exact congrArg (fun F : (Fin n →₀ ℤ) →+ Additive P => Additive.toMul (F v)) key

/-- `(𝔾_mⁿ)(P) = Pⁿ`: a point is determined by its values at the coordinates, and every value
occurs.
Catalogue: qt-def-p-points-x-p-of-a-positive-space. -/
theorem PositiveTorus.standard_coordinates_bijective (n : ℕ) (P : Type w)
    [ClusterAlgebra.CoefficientSemifield P] :
    Function.Bijective (fun (l : (PositiveTorus.standard n).Point P) (j : Fin n) =>
      l.toFun ((PositiveTorus.standard n).character (Finsupp.single j 1))) := by
  refine ⟨fun l l' e => ?_, fun x => ?_⟩
  · obtain ⟨l₀, -, h⟩ := PositiveTorus.standard_existsUnique_coordinates n P
      (fun j => l.toFun ((PositiveTorus.standard n).character (Finsupp.single j 1)))
    exact (h l fun _ => rfl).trans (h l' fun j => (congrFun e j).symm).symm
  · obtain ⟨l, hl, -⟩ := PositiveTorus.standard_existsUnique_coordinates n P x
    exact ⟨l, funext hl⟩

/-- The homomorphism `ℤ² → ℤ^t`, `v ↦ c v₀`: the values at the characters of the tropical point of
`𝔾_m²` with coordinates `(c, 0)`. -/
def firstCoordinateHom (c : ℤ) : Multiplicative (Fin 2 →₀ ℤ) →* Tropical ℤᵒᵈ where
  toFun v := Tropical.trop (OrderDual.toDual (c * v.toAdd 0))
  map_one' := by
    change Tropical.trop (OrderDual.toDual (c * (0 : Fin 2 →₀ ℤ) 0)) = 1
    rw [Finsupp.zero_apply, mul_zero]
    rfl
  map_mul' v w := by
    change Tropical.trop (OrderDual.toDual (c * (v.toAdd + w.toAdd) 0)) = _
    rw [Finsupp.add_apply, mul_add]
    rfl

/-- Every chart matters. On the two-chart `𝔾_m²` glued by `x ↦ x, y ↦ y(1 + x)` take the tropical
coordinate `b` on `y` of the chart `false`. In the chart `true` it reads `b' + max(0, a')`, so `b`
is convex. Its negative `-b` is additive in the coordinates of the chart `false`, but reads
`-b' - max(0, a')` in the chart `true` and fails there at `(1, 0)`, `(-1, 0)`: `0 ≤ -1 + 0` is
false. So `-b` is not convex, though a definition testing the chart `false` alone accepts it.
Catalogue: qt-def-convex-function. -/
theorem isConvex_rankTwoSpace_coordinate :
    RankTwo.rankTwoSpace.IsConvex (Chaotic.of false) ℤ
        (fun l => RankTwo.coord l (Finsupp.single 1 1)) ∧
      ¬ RankTwo.rankTwoSpace.IsConvex (Chaotic.of false) ℤ
        (fun l => -RankTwo.coord l (Finsupp.single 1 1)) ∧
      ∀ l₁ l₂ l₃ : (PositiveTorus.standard 2).Point (Tropical ℤᵒᵈ),
        (∀ v, l₃.toFun ((PositiveTorus.standard 2).character v) =
          l₁.toFun ((PositiveTorus.standard 2).character v) *
            l₂.toFun ((PositiveTorus.standard 2).character v)) →
        -RankTwo.coord l₃ (Finsupp.single 1 1) =
          -RankTwo.coord l₁ (Finsupp.single 1 1) + -RankTwo.coord l₂ (Finsupp.single 1 1) := by
  have hcoord : ∀ (l₁ l₂ l₃ : (PositiveTorus.standard 2).Point (Tropical ℤᵒᵈ)),
      (∀ v, l₃.toFun ((PositiveTorus.standard 2).character v) =
        l₁.toFun ((PositiveTorus.standard 2).character v) *
          l₂.toFun ((PositiveTorus.standard 2).character v)) →
      ∀ v, RankTwo.coord l₃ v = RankTwo.coord l₁ v + RankTwo.coord l₂ v := fun l₁ l₂ l₃ h v =>
    congrArg (fun t : Tropical ℤᵒᵈ => OrderDual.ofDual (Tropical.untrop t)) (h v)
  have htrue : ∀ l : (PositiveTorus.standard 2).Point (Tropical ℤᵒᵈ),
      RankTwo.coord (RankTwo.rankTwoSpace.ofChart
          (Chaotic.hom (Chaotic.of true) (Chaotic.of false)) l) (Finsupp.single 1 1) =
        RankTwo.coord l (Finsupp.single 1 1) + max 0 (RankTwo.coord l (Finsupp.single 0 1)) :=
    fun l => (tropicalization_rankTwo ℤ l).2
  have hle : ∀ (l₁ l₂ l₃ : (PositiveTorus.standard 2).Point (Tropical ℤᵒᵈ)),
      (∀ v, l₃.toFun ((PositiveTorus.standard 2).character v) =
        l₁.toFun ((PositiveTorus.standard 2).character v) *
          l₂.toFun ((PositiveTorus.standard 2).character v)) →
      RankTwo.coord (RankTwo.rankTwoSpace.ofChart
          (Chaotic.hom (Chaotic.of true) (Chaotic.of false)) l₃) (Finsupp.single 1 1) ≤
        RankTwo.coord (RankTwo.rankTwoSpace.ofChart
            (Chaotic.hom (Chaotic.of true) (Chaotic.of false)) l₁) (Finsupp.single 1 1) +
          RankTwo.coord (RankTwo.rankTwoSpace.ofChart
            (Chaotic.hom (Chaotic.of true) (Chaotic.of false)) l₂) (Finsupp.single 1 1) := by
    intro l₁ l₂ l₃ h
    rw [htrue, htrue, htrue, hcoord l₁ l₂ l₃ h (Finsupp.single 1 1),
      hcoord l₁ l₂ l₃ h (Finsupp.single 0 1)]
    have hm : max 0 (RankTwo.coord l₁ (Finsupp.single 0 1) +
          RankTwo.coord l₂ (Finsupp.single 0 1)) ≤
        max 0 (RankTwo.coord l₁ (Finsupp.single 0 1)) +
          max 0 (RankTwo.coord l₂ (Finsupp.single 0 1)) :=
      max_le (add_nonneg (le_max_left _ _) (le_max_left _ _))
        (add_le_add (le_max_right _ _) (le_max_right _ _))
    linarith
  refine ⟨fun α f l₁ l₂ l₃ h => ?_, fun h => ?_, fun l₁ l₂ l₃ h => ?_⟩
  · rcases α with _ | _
    · exact le_of_eq (hcoord l₁ l₂ l₃ h (Finsupp.single 1 1))
    · exact hle l₁ l₂ l₃ h
  · let p : ℤ → (PositiveTorus.standard 2).Point (Tropical ℤᵒᵈ) := fun c =>
      CharacterExt.pointOfHom (PositiveTorus.standard 2) (firstCoordinateHom c)
    have hp : ∀ (c : ℤ) (v : Fin 2 →₀ ℤ), RankTwo.coord (p c) v = c * v 0 := fun c v =>
      congrArg (fun t : Tropical ℤᵒᵈ => OrderDual.ofDual (Tropical.untrop t))
        (CharacterExt.pointOfHom_character (PositiveTorus.standard 2) (firstCoordinateHom c) v)
    have hmul : ∀ v : Fin 2 →₀ ℤ, (p 0).toFun ((PositiveTorus.standard 2).character v) =
        (p 1).toFun ((PositiveTorus.standard 2).character v) *
          (p (-1)).toFun ((PositiveTorus.standard 2).character v) := fun v => by
      rw [CharacterExt.pointOfHom_character, CharacterExt.pointOfHom_character,
        CharacterExt.pointOfHom_character]
      change Tropical.trop (OrderDual.toDual (0 * v 0)) =
        Tropical.trop (OrderDual.toDual (1 * v 0 + -1 * v 0))
      congr 2
      ring
    have key := h (Chaotic.of true) (Chaotic.hom (Chaotic.of true) (Chaotic.of false))
      (p 1) (p (-1)) (p 0) hmul
    have key' : -(RankTwo.coord (p 0) (Finsupp.single 1 1) +
          max 0 (RankTwo.coord (p 0) (Finsupp.single 0 1))) ≤
        -(RankTwo.coord (p 1) (Finsupp.single 1 1) +
            max 0 (RankTwo.coord (p 1) (Finsupp.single 0 1))) +
          -(RankTwo.coord (p (-1)) (Finsupp.single 1 1) +
            max 0 (RankTwo.coord (p (-1)) (Finsupp.single 0 1))) := by
      rw [← htrue (p 0), ← htrue (p 1), ← htrue (p (-1))]
      exact key
    simp only [hp, Finsupp.single_apply] at key'
    norm_num at key'
  · rw [hcoord l₁ l₂ l₃ h (Finsupp.single 1 1)]
    ring

end Coordinates

end PositiveSpaceSanity

namespace PositiveSpaceSanity

/-- The function `x − 1` on `𝔾_m` is not positive: a ratio of two nonzero Laurent polynomials with
non-negative coefficients does not vanish at `x = 1`, where `x − 1` does. -/
theorem x_sub_one_notMem_positiveFunctions :
    algebraMap (AddMonoidAlgebra ℚ ℤ) (torusScheme ℚ ℤ).functionField
      (AddMonoidAlgebra.single 1 1) - 1 ∉
      ({ Λ := ℤ } : PositiveTorus).positiveFunctions := by
  rintro ⟨a, b, ha, -, hapos, -, h⟩
  -- the value at `x = 1`: the sum of the coefficients
  let ε : AddMonoidAlgebra ℚ ℤ →ₐ[ℚ] ℚ := AddMonoidAlgebra.lift ℚ ℚ ℤ 1
  have hε (c : AddMonoidAlgebra ℚ ℤ) : ε c = c.coeff.sum fun _ r => r := by
    simp [ε, AddMonoidAlgebra.lift_apply]
  have hinj : Function.Injective
      (algebraMap (AddMonoidAlgebra ℚ ℤ) (torusScheme ℚ ℤ).functionField) :=
    IsFractionRing.injective (LaurentPolynomial ℚ) _
  have hab : (AddMonoidAlgebra.single (1 : ℤ) (1 : ℚ) - 1) * b = a := by
    apply hinj
    rw [map_mul, map_sub, map_one, h]
  have hx : ε (AddMonoidAlgebra.single (1 : ℤ) (1 : ℚ)) = 1 := by
    rw [hε, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index rfl]
  have h0 : ε a = 0 := by
    rw [← hab, map_mul, map_sub, map_one, hx, sub_self, zero_mul]
  rw [hε, Finsupp.sum] at h0
  have hz : ∀ v ∈ a.coeff.support, a.coeff v = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hapos v).mp h0
  apply ha
  rw [← AddMonoidAlgebra.coeff_eq_zero]
  ext v
  by_cases hv : v ∈ a.coeff.support
  · exact hz v hv
  · simpa using hv

/-- The positivity of the inverse is a condition of its own. The pullback `x ↦ x + 1` of the
one-sided `exists_positiveBirationalIsomorphism_add_one` belongs to no isomorphism of `Pos` of
`𝔾_m`: the inverse would send the positive function `x` to `x − 1`, which is not positive. -/
theorem not_exists_positiveBirationalIso_add_one :
    ¬ ∃ ψ : PositiveBirationalIso ({ Λ := ℤ } : PositiveTorus) { Λ := ℤ },
      ψ.pullback (algebraMap (AddMonoidAlgebra ℚ ℤ) (torusScheme ℚ ℤ).functionField
        (AddMonoidAlgebra.single 1 1)) =
      algebraMap (AddMonoidAlgebra ℚ ℤ) (torusScheme ℚ ℤ).functionField
        (AddMonoidAlgebra.single 1 1) + 1 := by
  rintro ⟨ψ, hψ⟩
  apply PositiveSpaceSanity.x_sub_one_notMem_positiveFunctions
  have hsymm : ψ.pullback.symm (algebraMap (AddMonoidAlgebra ℚ ℤ)
      (torusScheme ℚ ℤ).functionField (AddMonoidAlgebra.single 1 1)) =
      algebraMap (AddMonoidAlgebra ℚ ℤ) (torusScheme ℚ ℤ).functionField
        (AddMonoidAlgebra.single 1 1) - 1 := by
    rw [RingEquiv.symm_apply_eq, map_sub, map_one, hψ, add_sub_cancel_right]
  rw [← hsymm]
  exact ψ.mapsTo_pullback_symm (({ Λ := ℤ } : PositiveTorus).character (1 : ℤ)).2

end PositiveSpaceSanity

namespace PositiveSpaceSanity

/-- The positive functions of a torus are closed under multiplication and division: they form a
multiplicative group inside the function field. -/
theorem div_mem_positiveFunctions (H : PositiveTorus) {f g : (torusScheme ℚ H.Λ).functionField}
    (hf : f ∈ H.positiveFunctions) (hg : g ∈ H.positiveFunctions) :
    f * g ∈ H.positiveFunctions ∧ f / g ∈ H.positiveFunctions := by
  refine ⟨latticeTorus.mul_mem_positiveRationalFunctions hf hg, ?_⟩
  rw [div_eq_mul_inv]
  exact latticeTorus.mul_mem_positiveRationalFunctions hf
    (latticeTorus.inv_mem_positiveRationalFunctions hg)

/-- The positive functions of a torus are closed under addition, so with
`div_mem_positiveFunctions` they form a semifield: for `f = a₁ / b₁` and `g = a₂ / b₂` the sum is
`(a₁ b₂ + a₂ b₁) / (b₁ b₂)`, and products and sums of Laurent polynomials with non-negative
coefficients have non-negative coefficients. -/
theorem add_mem_positiveFunctions (H : PositiveTorus) {f g : (torusScheme ℚ H.Λ).functionField}
    (hf : f ∈ H.positiveFunctions) (hg : g ∈ H.positiveFunctions) :
    f + g ∈ H.positiveFunctions := by
  classical
  obtain ⟨a₁, b₁, ha₁, hb₁, ha₁', hb₁', h₁⟩ := hf
  obtain ⟨a₂, b₂, ha₂, hb₂, ha₂', hb₂', h₂⟩ := hg
  have hmul : ∀ {a b : AddMonoidAlgebra ℚ H.Λ}, (∀ v, 0 ≤ a.coeff v) → (∀ v, 0 ≤ b.coeff v) →
      ∀ v, 0 ≤ (a * b).coeff v := by
    intro a b ha hb v
    rw [AddMonoidAlgebra.coeff_mul]
    refine Finset.sum_nonneg fun m₁ _ => Finset.sum_nonneg fun m₂ _ => ?_
    dsimp only
    split_ifs
    exacts [mul_nonneg (ha m₁) (hb m₂), le_rfl]
  have h12 : a₁ * b₂ ≠ 0 := mul_ne_zero ha₁ hb₂
  refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, fun h => h12 ?_, mul_ne_zero hb₁ hb₂, fun v => ?_,
    hmul hb₁' hb₂', ?_⟩
  · refine AddMonoidAlgebra.coeff_eq_zero.mp (Finsupp.ext fun v => ?_)
    rw [Finsupp.zero_apply]
    have hv := congrArg (fun x : AddMonoidAlgebra ℚ H.Λ => x.coeff v) h
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_zero,
      Finsupp.coe_zero, Pi.zero_apply] at hv
    exact le_antisymm (by linarith [hmul ha₂' hb₁' v]) (hmul ha₁' hb₂' v)
  · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact add_nonneg (hmul ha₁' hb₂' v) (hmul ha₂' hb₁' v)
  · rw [map_add, map_mul, map_mul, map_mul, ← h₁, ← h₂]
    ring

end PositiveSpaceSanity

namespace PositiveSpaceSanity

/-- The positive functions of a torus are generated, as a semifield, by the characters: a set of
rational functions that contains the characters `X^v` and is closed under `+`, `×` and `÷`
contains every positive function. A positive function is `a / b` with `a, b` non-zero sums of
characters. -/
theorem positiveFunctions_subset_of_character_mem (H : PositiveTorus)
    (S : Set (torusScheme ℚ H.Λ).functionField)
    (hchar : ∀ v, (H.character v : (torusScheme ℚ H.Λ).functionField) ∈ S)
    (hadd : ∀ f ∈ S, ∀ g ∈ S, f + g ∈ S) (hdiv : ∀ f ∈ S, ∀ g ∈ S, f / g ∈ S) :
    H.positiveFunctions ⊆ S := by
  classical
  have hnat : ∀ (v : H.Λ) (n : ℕ), n ≠ 0 →
      CharacterExt.natMap H (AddMonoidAlgebra.single v n) ∈ S := by
    intro v n hn
    induction n with
    | zero => exact absurd rfl hn
    | succ n ih =>
      have h1 : CharacterExt.natMap H (AddMonoidAlgebra.single v 1) ∈ S := by
        rw [CharacterExt.natMap_single, Nat.cast_one]
        exact hchar v
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exact h1
      · rw [AddMonoidAlgebra.single_add, map_add]
        exact hadd _ (ih hpos.ne') _ h1
  have hsum : ∀ a : AddMonoidAlgebra ℕ H.Λ, a ≠ 0 → CharacterExt.natMap H a ∈ S := by
    intro a
    induction a using AddMonoidAlgebra.induction with
    | zero => exact fun h => absurd rfl h
    | single_add m r x hm hr ih =>
      intro _
      by_cases hx : x = 0
      · rw [hx, add_zero]
        exact hnat m r hr
      · rw [map_add]
        exact hadd _ (hnat m r hr) _ (ih hx)
  intro f hf
  obtain ⟨a, b, ha, hb, h⟩ := CharacterExt.natRep H ⟨f, hf⟩
  have hb0 : CharacterExt.natMap H b ≠ 0 :=
    (map_ne_zero_iff _ (CharacterExt.natMap_injective H)).mpr hb
  have hfab : f = CharacterExt.natMap H a / CharacterExt.natMap H b := by
    rw [eq_div_iff hb0]
    exact h
  rw [hfab]
  exact hdiv _ (hsum a ha) _ (hsum b hb)

/-- `Q₊(H)` is the semifield generated by the characters: the smallest set of rational functions
that contains the characters and is closed under `+`, `×` and `÷`. -/
theorem positiveFunctions_eq_sInter (H : PositiveTorus) :
    H.positiveFunctions = ⋂₀ {S : Set (torusScheme ℚ H.Λ).functionField |
      (∀ v, (H.character v : (torusScheme ℚ H.Λ).functionField) ∈ S) ∧
      (∀ f ∈ S, ∀ g ∈ S, f + g ∈ S) ∧ (∀ f ∈ S, ∀ g ∈ S, f * g ∈ S) ∧
      ∀ f ∈ S, ∀ g ∈ S, f / g ∈ S} := by
  refine Set.Subset.antisymm (Set.subset_sInter fun S hS => ?_) (Set.sInter_subset_of_mem ?_)
  · exact positiveFunctions_subset_of_character_mem H S hS.1 hS.2.1 hS.2.2.2
  · exact ⟨fun v => (H.character v).2, fun f hf g hg => add_mem_positiveFunctions H hf hg,
      fun f hf g hg => (div_mem_positiveFunctions H hf hg).1,
      fun f hf g hg => (div_mem_positiveFunctions H hf hg).2⟩

/-- In the groupoid `PositiveTorus.Birational` a morphism is positive in both directions: the
shift `x ↦ x + 1` of `𝔾_m`, whose pullback is positive in one direction only
(`exists_positiveBirationalIsomorphism_add_one`), is the pullback of no morphism `𝔾_m ⟶ 𝔾_m` of
the groupoid. -/
theorem birational_not_exists_hom_add_one :
    ¬ ∃ ψ : gmB ⟶ gmB,
      (algebraMap (AddMonoidAlgebra ℚ ℤ) (torusScheme ℚ ℤ).functionField
        (AddMonoidAlgebra.single 1 1) + 1 : (torusScheme ℚ ℤ).functionField) =
      ψ.pullback (algebraMap (AddMonoidAlgebra ℚ ℤ) (torusScheme ℚ ℤ).functionField
        (AddMonoidAlgebra.single 1 1)) :=
  fun ⟨ψ, hψ⟩ => not_exists_positiveBirationalIso_add_one ⟨ψ, hψ.symm⟩

end PositiveSpaceSanity

namespace PositiveSpaceSanity

universe w

/-- Change of semifield on the points of a torus: a map `φ : P → P'` that preserves `+` and `×`
sends a `P`-point `l` to the `P'`-point `φ ∘ l`. -/
def pointMapCoeff {H : PositiveTorus} {P P' : Type w} [ClusterAlgebra.CoefficientSemifield P]
    [ClusterAlgebra.CoefficientSemifield P'] (φ : P → P') (hadd : ∀ a b, φ (a + b) = φ a + φ b)
    (hmul : ∀ a b, φ (a * b) = φ a * φ b) (l : H.Point P) : H.Point P' where
  toFun f := φ (l.toFun f)
  map_add' f g h e := by rw [l.map_add' f g h e, hadd]
  map_mul' f g h e := by rw [l.map_mul' f g h e, hmul]

/-- The identification of `X(P)` with the points of a chart is functorial in the semifield `P`:
the transport `ψ_{f,*}` from the chart `α` commutes with the change of semifield along a map
`φ : P → P'` that preserves `+` and `×`. -/
theorem ofChart_pointMapCoeff (X : PositiveSpace.{0}) {α α₀ : X.G} (f : α ⟶ α₀) {P P' : Type w}
    [ClusterAlgebra.CoefficientSemifield P] [ClusterAlgebra.CoefficientSemifield P'] (φ : P → P')
    (hadd : ∀ a b, φ (a + b) = φ a + φ b) (hmul : ∀ a b, φ (a * b) = φ a * φ b)
    (l : (X.ψ.obj α).Point P) :
    X.ofChart f (pointMapCoeff φ hadd hmul l) = pointMapCoeff φ hadd hmul (X.ofChart f l) :=
  rfl

/-- The action of the fundamental group on `X(P)` is functorial in the semifield `P`: it commutes
with the change of semifield along a map `φ : P → P'` that preserves `+` and `×`. -/
theorem fundamentalGroupAction_pointMapCoeff (X : PositiveSpace.{0}) (α₀ : X.G) {P P' : Type w}
    [ClusterAlgebra.CoefficientSemifield P] [ClusterAlgebra.CoefficientSemifield P'] (φ : P → P')
    (hadd : ∀ a b, φ (a + b) = φ a + φ b) (hmul : ∀ a b, φ (a * b) = φ a * φ b)
    (γ : Aut α₀) (l : X.points α₀ P) :
    X.fundamentalGroupAction α₀ P' γ (pointMapCoeff φ hadd hmul l) =
      pointMapCoeff φ hadd hmul (X.fundamentalGroupAction α₀ P γ l) :=
  rfl

end PositiveSpaceSanity

namespace PositiveSpaceSanity

/-! ### The positive space of an atlas with several charts, and of an equivariant atlas -/

/-- The coordinate field map of a chart extends its coordinates: on a Laurent polynomial `a` it
is the rational function `a` of the chart's coordinates on `Y`. -/
theorem coordinateFieldMap_algebraMap {Y : Scheme.{0}} [IrreducibleSpace Y] {n : ℕ}
    (A : PositiveAtlas Y n) (α : A.Index) (a : 𝕃 n) :
    A.coordinateFieldMap α (algebraMap (𝕃 n) (torusScheme ℚ (Fin n →₀ ℤ)).functionField a) =
      (A.chart α).coordinates a :=
  IsLocalization.lift_eq _ _

/-- The transition between two charts is the change of coordinates: a rational function `y` of
the coordinates of the chart `β` is the rational function `transition α β y` of the coordinates
of the chart `α`. -/
theorem coordinateFieldMap_transition {Y : Scheme.{0}} [IrreducibleSpace Y] {n : ℕ}
    (A : PositiveAtlas Y n) (α β : A.Index) (y : (torusScheme ℚ (Fin n →₀ ℤ)).functionField) :
    A.coordinateFieldMap α (A.transition α β y) = A.coordinateFieldMap β y :=
  congrArg Subtype.val ((RingEquiv.ofBijective (A.coordinateFieldMap α).rangeRestrict
    ⟨fun _ _ h => (A.coordinateFieldMap α).injective (congrArg Subtype.val h),
      (A.coordinateFieldMap α).rangeRestrict_surjective⟩).apply_symm_apply _)

/-- What the morphisms of the positive space of an atlas are, for every atlas: the morphism from
the chart `α` to the chart `β` pulls a rational function `y` of the coordinates of `β` back to
the same function of `Y`, written in the coordinates of `α`. As the coordinate field map of `α`
is injective, this fixes the morphism. -/
theorem coordinateFieldMap_toPositiveSpace_map {Y : Scheme.{0}} [IrreducibleSpace Y] {n : ℕ}
    (A : PositiveAtlas Y n) {α β : A.toPositiveSpace.G} (f : α ⟶ β)
    (y : (torusScheme ℚ (Fin n →₀ ℤ)).functionField) :
    A.coordinateFieldMap α.as ((A.toPositiveSpace.ψ.map f).pullback y) =
      A.coordinateFieldMap β.as y :=
  coordinateFieldMap_transition A α.as β.as y

open StandardTorusAtlas in
/-- The atlas of the tests below, read through its coordinate field maps: it has one chart for
each positive rational number `α`, the translation `x ↦ α x` of `𝔾_m`, which reads the monomial
`x^m` as the function `α^m x^m` of the torus. -/
theorem coordinateFieldMap_translationAtlas_single (α : {c : ℚ // 0 < c}) (m : Fin 1 →₀ ℤ) :
    translationAtlas.coordinateFieldMap α
        (algebraMap (𝕃 1) (torusScheme ℚ (Fin 1 →₀ ℤ)).functionField (.single m 1)) =
      algebraMap (𝕃 1) (standardTorus 1).functionField (.single m ((α : ℚ) ^ m 0)) := by
  refine (coordinateFieldMap_algebraMap translationAtlas α _).trans ?_
  change (Scheme.PartialIso.ofIso (specIso (translationRingAut α))).coordinates _ = _
  rw [coordinates_ofIso_specIso, translationRingAut_single, mul_one]

open StandardTorusAtlas in
/-- The positive space of an atlas with more than one chart, and its transitions computed: for
the atlas of the translated charts of `𝔾_m`, the morphism from the chart `α` to the chart `β`
pulls the monomial `x^m` back to `(β / α)^m x^m`. -/
theorem toPositiveSpace_translationAtlas_map (α β : {c : ℚ // 0 < c})
    (f : (⟨α⟩ : translationAtlas.toPositiveSpace.G) ⟶ ⟨β⟩) (m : Fin 1 →₀ ℤ) :
    (translationAtlas.toPositiveSpace.ψ.map f).pullback
        (algebraMap (𝕃 1) (torusScheme ℚ (Fin 1 →₀ ℤ)).functionField (.single m 1)) =
      algebraMap (𝕃 1) (torusScheme ℚ (Fin 1 →₀ ℤ)).functionField
        (.single m (((β : ℚ) / α) ^ m 0)) := by
  apply (translationAtlas.coordinateFieldMap α).injective
  refine (coordinateFieldMap_toPositiveSpace_map translationAtlas f _).trans ?_
  refine (coordinateFieldMap_translationAtlas_single β m).trans ?_
  refine Eq.trans ?_ (coordinateFieldMap_algebraMap translationAtlas α _).symm
  change _ = (Scheme.PartialIso.ofIso (specIso (translationRingAut α))).coordinates _
  rw [coordinates_ofIso_specIso, translationRingAut_single]
  congr 2
  rw [div_zpow, mul_div_cancel₀ _ (zpow_ne_zero _ α.2.ne')]

open StandardTorusAtlas in
/-- In the positive space of the translated charts of `𝔾_m`, the morphism from the chart `1` to
the chart `2` pulls the coordinate `x` back to `2 x`: it is not the identity. -/
theorem toPositiveSpace_translationAtlas_map_two
    (f : (⟨(1 : {c : ℚ // 0 < c})⟩ : translationAtlas.toPositiveSpace.G) ⟶
      ⟨(⟨2, two_pos⟩ : {c : ℚ // 0 < c})⟩) :
    (translationAtlas.toPositiveSpace.ψ.map f).pullback
        (algebraMap (𝕃 1) (torusScheme ℚ (Fin 1 →₀ ℤ)).functionField (𝕩 (0 : Fin 1))) =
      algebraMap (𝕃 1) (torusScheme ℚ (Fin 1 →₀ ℤ)).functionField
        (.single (Finsupp.single 0 1) 2) ∧
    (translationAtlas.toPositiveSpace.ψ.map f).pullback
        (algebraMap (𝕃 1) (torusScheme ℚ (Fin 1 →₀ ℤ)).functionField (𝕩 (0 : Fin 1))) ≠
      algebraMap (𝕃 1) (torusScheme ℚ (Fin 1 →₀ ℤ)).functionField (𝕩 (0 : Fin 1)) := by
  have h2 : (((⟨2, two_pos⟩ : {c : ℚ // 0 < c}) : ℚ) / ((1 : {c : ℚ // 0 < c}) : ℚ)) ^
      (Finsupp.single (0 : Fin 1) (1 : ℤ)) 0 = 2 := by
    simp
  have key := (toPositiveSpace_translationAtlas_map 1 ⟨2, two_pos⟩ f (Finsupp.single 0 1)).trans
    (congrArg (fun c : ℚ => algebraMap (𝕃 1) (torusScheme ℚ (Fin 1 →₀ ℤ)).functionField
      (AddMonoidAlgebra.single (Finsupp.single (0 : Fin 1) (1 : ℤ)) c)) h2)
  refine ⟨key, fun e => ?_⟩
  have e' := standardTorus.single_eq_single_right
    (IsFractionRing.injective (𝕃 1) (torusScheme ℚ (Fin 1 →₀ ℤ)).functionField (key.symm.trans e))
  norm_num at e'

open StandardTorusAtlas in
/-- For the translations of `𝔾_m`, the lattice automorphism that the equivariance of the atlas
of translated charts attaches to a translation `γ` and a chart `α` is the identity: the
translation carries the monomial `x^m` of the chart `α` to the monomial `x^m` of the chart
`γ α`, and to no other. -/
theorem isEquivariant_translationAtlas_choose (γ α : {c : ℚ // 0 < c}) (m : Fin 1 →₀ ℤ) :
    (isEquivariant_translationAtlas γ α).choose m = m := by
  classical
  set e := (isEquivariant_translationAtlas γ α).choose with he
  have hspec := (isEquivariant_translationAtlas γ α).choose_spec
  rw [← he] at hspec
  have key := Scheme.PartialIso.coordinates_trans_ofIso (translationAtlas.chart α)
    ((specAut.comp translationRingAut) γ : standardTorus 1 ≅ standardTorus 1)
  have h1 := congrArg (fun φ : 𝕃 1 →+* (standardTorus 1).functionField =>
    φ (AddMonoidAlgebra.single m 1)) (key.symm.trans hspec)
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] at h1
  have h2 : (AddMonoidAlgebra.domCongr ℚ ℚ e).toRingEquiv (AddMonoidAlgebra.single m 1) =
      AddMonoidAlgebra.single (e m) 1 := AddMonoidAlgebra.domCongr_single (R := ℚ) e m 1
  rw [h2] at h1
  have h3 := (functionFieldMap_coordinates_translationAtlas γ α (γ • α) m (e m)).1 h1
  by_contra hne
  have h4 := congrArg (fun a : 𝕃 1 => a.coeff m) h3
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_true, if_neg hne] at h4
  exact zpow_ne_zero _ (γ * α).2.ne' h4

open StandardTorusAtlas in
/-- The positive space of an atlas equivariant for a group that is not trivial, with its
morphisms computed: for the atlas of the translated charts of `𝔾_m` and the group `ℚ_{>0}` of
translations, a morphism `f` from the chart `α` to the chart `β` over the translation `γ = f.2`
pulls the monomial `x^m` back to `(β / (γ α))^m x^m`. -/
theorem toPositiveSpaceOfEquivariant_translationAtlas_map (α β : {c : ℚ // 0 < c})
    (f : ((⟨α⟩, SingleObj.star _) :
      (translationAtlas.toPositiveSpaceOfEquivariant isEquivariant_translationAtlas).G) ⟶
        (⟨β⟩, SingleObj.star _)) (m : Fin 1 →₀ ℤ) :
    ((translationAtlas.toPositiveSpaceOfEquivariant isEquivariant_translationAtlas).ψ.map
        f).pullback
        (algebraMap (𝕃 1) (torusScheme ℚ (Fin 1 →₀ ℤ)).functionField (.single m 1)) =
      algebraMap (𝕃 1) (torusScheme ℚ (Fin 1 →₀ ℤ)).functionField
        (.single m (((β : ℚ) / ((show {c : ℚ // 0 < c} from f.2) * α : {c : ℚ // 0 < c})) ^
          m 0)) := by
  have ht := toPositiveSpace_translationAtlas_map ((show {c : ℚ // 0 < c} from f.2) • α) β ⟨⟩ m
  change latticeTorus.monomialPullback
      (isEquivariant_translationAtlas (show {c : ℚ // 0 < c} from f.2) α).choose.symm
      (translationAtlas.transition ((show {c : ℚ // 0 < c} from f.2) • α) β _) = _
  change translationAtlas.transition ((show {c : ℚ // 0 < c} from f.2) • α) β _ = _ at ht
  rw [ht, latticeTorus.monomialPullback_algebraMap, AddMonoidAlgebra.domCongr_single]
  have hm : (isEquivariant_translationAtlas (show {c : ℚ // 0 < c} from f.2) α).choose.symm m =
      m := by
    rw [AddEquiv.symm_apply_eq, isEquivariant_translationAtlas_choose]
  rw [hm]
  rfl

open StandardTorusAtlas in
/-- In the positive space of the translated charts of `𝔾_m` with the group of translations, a
loop at a chart over the translation `γ = f.2` pulls the coordinate `x` back to `γ⁻¹ x`, and it
is the identity only over `γ = 1`: the group of translations acts faithfully. -/
theorem toPositiveSpaceOfEquivariant_translationAtlas_loop (α : {c : ℚ // 0 < c})
    (f : ((⟨α⟩, SingleObj.star _) :
      (translationAtlas.toPositiveSpaceOfEquivariant isEquivariant_translationAtlas).G) ⟶
        (⟨α⟩, SingleObj.star _)) :
    ((translationAtlas.toPositiveSpaceOfEquivariant isEquivariant_translationAtlas).ψ.map
        f).pullback
        (algebraMap (𝕃 1) (torusScheme ℚ (Fin 1 →₀ ℤ)).functionField (𝕩 (0 : Fin 1))) =
      algebraMap (𝕃 1) (torusScheme ℚ (Fin 1 →₀ ℤ)).functionField
        (.single (Finsupp.single 0 1) ((show {c : ℚ // 0 < c} from f.2 : ℚ)⁻¹)) ∧
    ((translationAtlas.toPositiveSpaceOfEquivariant isEquivariant_translationAtlas).ψ.map f =
        𝟙 _ → (show {c : ℚ // 0 < c} from f.2) = 1) := by
  have h2 : ((α : ℚ) / ((show {c : ℚ // 0 < c} from f.2) * α : {c : ℚ // 0 < c})) ^
      (Finsupp.single (0 : Fin 1) (1 : ℤ)) 0 = (show {c : ℚ // 0 < c} from f.2 : ℚ)⁻¹ := by
    have hα : (α : ℚ) ≠ 0 := α.2.ne'
    have hγ : ((show {c : ℚ // 0 < c} from f.2 : {c : ℚ // 0 < c}) : ℚ) ≠ 0 :=
      (show {c : ℚ // 0 < c} from f.2).2.ne'
    have hmul : (((show {c : ℚ // 0 < c} from f.2) * α : {c : ℚ // 0 < c}) : ℚ) =
        ((show {c : ℚ // 0 < c} from f.2 : {c : ℚ // 0 < c}) : ℚ) * (α : ℚ) := rfl
    rw [hmul, Finsupp.single_eq_same, zpow_one]
    field_simp
  have key := (toPositiveSpaceOfEquivariant_translationAtlas_map α α f (Finsupp.single 0 1)).trans
    (congrArg (fun c : ℚ => algebraMap (𝕃 1) (torusScheme ℚ (Fin 1 →₀ ℤ)).functionField
      (AddMonoidAlgebra.single (Finsupp.single (0 : Fin 1) (1 : ℤ)) c)) h2)
  refine ⟨key, fun hf => ?_⟩
  rw [hf] at key
  have e' := standardTorus.single_eq_single_right
    (IsFractionRing.injective (𝕃 1) (torusScheme ℚ (Fin 1 →₀ ℤ)).functionField key)
  exact Subtype.ext (inv_eq_one.mp e'.symm)

end PositiveSpaceSanity

namespace PositiveSpaceSanity

open StandardTorusAtlas in
/-- The inclusion `toPos` on an isomorphism of `Pos` that does not commute with the inversion of
the torus: the positive map of the transition from the chart `1` to the chart `2` of the
translated charts of `𝔾_m` pulls the coordinate `x` back to `2 x` (read in the coordinate `x⁻¹`
it would give `x / 2`). -/
theorem toPos_translationAtlas_map_two
    (f : (⟨(1 : {c : ℚ // 0 < c})⟩ : translationAtlas.toPositiveSpace.G) ⟶
      ⟨(⟨2, two_pos⟩ : {c : ℚ // 0 < c})⟩) :
    ((PositiveTorus.Birational.toPos.map (translationAtlas.toPositiveSpace.ψ.map f)).pullback
        ((PositiveTorus.standard 1).character (Finsupp.single 0 1))).1 =
      algebraMap (𝕃 1) (torusScheme ℚ (Fin 1 →₀ ℤ)).functionField
        (.single (Finsupp.single 0 1) 2) :=
  (toPositiveSpace_translationAtlas_map_two f).1

open StandardTorusAtlas in
/-- The action of a loop that does not commute with the inversion of the torus, on the points
over every semifield: in the positive space of the translated charts of `𝔾_m` with the group of
translations, the loop over the translation `γ` divides the coordinate `x` of a point `l` by the
value of `l` at the constant function `γ`. -/
theorem fundamentalGroupAction_translationAtlas_loop {P : Type}
    [ClusterAlgebra.CoefficientSemifield P] (α : {c : ℚ // 0 < c})
    (g : Aut ((⟨α⟩, SingleObj.star _) :
      (translationAtlas.toPositiveSpaceOfEquivariant isEquivariant_translationAtlas).G))
    (l : (translationAtlas.toPositiveSpaceOfEquivariant isEquivariant_translationAtlas).points
      (⟨α⟩, SingleObj.star _) P)
    (c : (PositiveTorus.standard 1).positiveFunctions)
    (hc : c.1 = algebraMap (𝕃 1) (torusScheme ℚ (Fin 1 →₀ ℤ)).functionField
      (.single 0 (show {c : ℚ // 0 < c} from g.hom.2 : ℚ))) :
    ((translationAtlas.toPositiveSpaceOfEquivariant
        isEquivariant_translationAtlas).fundamentalGroupAction _ P g l).toFun
        ((PositiveTorus.standard 1).character (Finsupp.single 0 1)) * l.toFun c =
      l.toFun ((PositiveTorus.standard 1).character (Finsupp.single 0 1)) := by
  refine (PositiveTorus.Point.map_mul' l _ c _ ?_).symm
  have key := (toPositiveSpaceOfEquivariant_translationAtlas_loop α g.hom).1
  change algebraMap (𝕃 1) (torusScheme ℚ (Fin 1 →₀ ℤ)).functionField (𝕩 (0 : Fin 1)) =
    (show (torusScheme ℚ (Fin 1 →₀ ℤ)).functionField from
      ((translationAtlas.toPositiveSpaceOfEquivariant isEquivariant_translationAtlas).ψ.map
        g.hom).pullback
        (algebraMap (𝕃 1) (torusScheme ℚ (Fin 1 →₀ ℤ)).functionField (𝕩 (0 : Fin 1)))) * c.1
  rw [hc, key, ← map_mul, AddMonoidAlgebra.single_mul_single, add_zero,
    inv_mul_cancel₀ (show {c : ℚ // 0 < c} from g.hom.2).2.ne']

end PositiveSpaceSanity

namespace PositiveSpaceSanity

open scoped ContDiff

/-- A semifield of points `P` and a torus with a basis of characters: a point is the same as its
values at the basis, so `H(P)` is `Pⁿ` in the coordinates of any basis.
Catalogue: qt-def-p-points-x-p-of-a-positive-space. -/
theorem point_basis_bijective {n : ℕ} (H : PositiveTorus) (b : Module.Basis (Fin n) ℤ H.Λ)
    (P : Type) [ClusterAlgebra.CoefficientSemifield P] :
    Function.Bijective fun (l : H.Point P) (j : Fin n) => l.toFun (H.character (b j)) := by
  refine ⟨fun l l' e => ?_, fun x => ?_⟩
  · have key : (CharacterExt.characterHom l).toIntLinearMap =
        (CharacterExt.characterHom l').toIntLinearMap :=
      b.ext fun j => congrArg Additive.ofMul (congrFun e j)
    refine AlgebraicGeometry.PositiveTorus.Point.ext (funext (CharacterExt.eq_of_character
      l.toFun l'.toFun l.map_add' l'.map_add' l.map_mul' l'.map_mul'
      (fun _ _ _ e => mul_right_cancel e) fun v => ?_))
    exact congrArg (fun F : H.Λ →ₗ[ℤ] Additive P => Additive.toMul (F v)) key
  · let A : H.Λ →+ Additive P := (b.constr ℤ fun j => Additive.ofMul (x j)).toAddMonoidHom
    let φ : Multiplicative H.Λ →* P :=
      { toFun := fun v => Additive.toMul (A v.toAdd)
        map_one' := congrArg Additive.toMul A.map_zero
        map_mul' := fun v w => congrArg Additive.toMul (A.map_add v.toAdd w.toAdd) }
    obtain ⟨l, hl, -⟩ := PositiveTorus.Point.existsUnique_character H P φ
    exact ⟨l, funext fun j => (hl (b j)).trans
      (congrArg Additive.toMul (b.constr_basis ℤ _ j))⟩

/-- A point preserves sums, here on `1 + X^v`: its value is `1 + l(X^v)` in the semifield.
Catalogue: qt-def-p-points-x-p-of-a-positive-space. -/
theorem point_toFun_one_add_character {H : PositiveTorus} {P : Type}
    [ClusterAlgebra.CoefficientSemifield P] (l : H.Point P) (v : H.Λ) (g : H.positiveFunctions)
    (hg : g.1 = 1 + (H.character v).1) :
    l.toFun g = 1 + l.toFun (H.character v) := by
  have h0 : l.toFun (H.character 0) = 1 := by
    have e := point_toFun_character_add H l 0 0
    rw [add_zero] at e
    exact mul_eq_left.mp e.symm
  rw [← h0]
  refine l.map_add' _ _ g ?_
  rw [hg]
  congr 1
  change 1 = algebraMap _ _ _
  rw [← AddMonoidAlgebra.one_def, map_one]

/-- The positive real numbers with addition and multiplication, a semifield. -/
@[instance_reducible] def posRealSemifield : ClusterAlgebra.CoefficientSemifield {x : ℝ // 0 < x} :=
  { (inferInstance : CommGroup {x : ℝ // 0 < x}),
    (inferInstance : AddCommSemigroup {x : ℝ // 0 < x}) with
    add_mul := fun a b c => Subtype.ext
      (show ((a : ℝ) + b) * c = (a : ℝ) * c + (b : ℝ) * c from _root_.add_mul _ _ _) }

section PosReal

attribute [local instance] posRealSemifield

/-- Positive real points: for every chart of a positive space and every basis of its characters,
the logarithms of the coordinates put `X(ℝ>0)` in bijection with `ℝⁿ`.
Catalogue: qt-def-p-points-x-p-of-a-positive-space. -/
theorem exists_points_posReal_logCoordinates (X : PositiveSpace.{0}) {α α₀ : X.G} (f : α ⟶ α₀)
    {n : ℕ} (b : Module.Basis (Fin n) ℤ (X.ψ.obj α).Λ) :
    ∃ e : X.points α₀ {x : ℝ // 0 < x} ≃ (Fin n → ℝ), ∀ (l : (X.ψ.obj α).Point {x : ℝ // 0 < x})
      (j : Fin n), e (X.ofChart f l) j =
        Real.log (l.toFun ((X.ψ.obj α).character (b j)) : ℝ) := by
  let lg : {x : ℝ // 0 < x} ≃ ℝ :=
    { toFun := fun x => Real.log x
      invFun := fun y => ⟨Real.exp y, Real.exp_pos y⟩
      left_inv := fun x => Subtype.ext (Real.exp_log x.2)
      right_inv := Real.log_exp }
  let chart := Equiv.ofBijective _ (ofChart_bijective (P := {x : ℝ // 0 < x}) X f)
  refine ⟨chart.symm.trans ((Equiv.ofBijective _ (point_basis_bijective _ b _)).trans
    (Equiv.arrowCongr (Equiv.refl _) lg)), fun l j => ?_⟩
  simp only [Equiv.trans_apply]
  rw [show chart.symm (X.ofChart f l) = l from chart.symm_apply_apply l]
  rfl

/-- The positive real points of the two charts of `𝔾_m²` glued by `x ↦ x, y ↦ y(1 + x)`: the
change of logarithmic coordinates is `(a, b) ↦ (a, b + log (1 + eᵃ))`, a smooth map, with no
point left out.
Catalogue: qt-def-p-points-x-p-of-a-positive-space. -/
theorem points_posReal_rankTwoSpace_logCoordinates
    (e e' : RankTwo.rankTwoSpace.points (Chaotic.of false) {x : ℝ // 0 < x} ≃ (Fin 2 → ℝ))
    (he : ∀ (l : (PositiveTorus.standard 2).Point {x : ℝ // 0 < x}) (j : Fin 2),
      e (RankTwo.rankTwoSpace.ofChart (Chaotic.hom (.of true) (.of false)) l) j =
        Real.log (l.toFun ((PositiveTorus.standard 2).character (Finsupp.single j 1)) : ℝ))
    (he' : ∀ (l : (PositiveTorus.standard 2).Point {x : ℝ // 0 < x}) (j : Fin 2),
      e' (RankTwo.rankTwoSpace.ofChart (𝟙 (Chaotic.of false)) l) j =
        Real.log (l.toFun ((PositiveTorus.standard 2).character (Finsupp.single j 1)) : ℝ)) :
    (∀ a : Fin 2 → ℝ, e' (e.symm a) 0 = a 0 ∧
      e' (e.symm a) 1 = a 1 + Real.log (1 + Real.exp (a 0))) ∧
      ContDiff ℝ ∞ fun a => e' (e.symm a) := by
  have key : ∀ a : Fin 2 → ℝ, e' (e.symm a) 0 = a 0 ∧
      e' (e.symm a) 1 = a 1 + Real.log (1 + Real.exp (a 0)) := by
    intro a
    obtain ⟨l, hl⟩ := (ofChart_bijective (P := {x : ℝ // 0 < x}) RankTwo.rankTwoSpace
      (Chaotic.hom (Chaotic.of true) (Chaotic.of false))).2 (e.symm a)
    have ha : ∀ j, a j =
        Real.log (l.toFun ((PositiveTorus.standard 2).character (Finsupp.single j 1)) : ℝ) :=
      fun j => ((congrArg (fun m => e m j) hl).trans
        (congrFun (e.apply_symm_apply a) j)).symm.trans (he l j)
    rw [← hl]
    have hb : ∀ j, e' (RankTwo.rankTwoSpace.ofChart (Chaotic.hom (.of true) (.of false)) l) j =
        Real.log ((PositiveTorus.Point.toFun (P := {x : ℝ // 0 < x})
          (RankTwo.rankTwoSpace.ofChart (Chaotic.hom (.of true) (.of false)) l)
          ((PositiveTorus.standard 2).character (Finsupp.single j 1)) : {x : ℝ // 0 < x}) : ℝ) :=
      fun j => by
      refine (congrArg (fun m => e' m j) (ofChart_id (P := {x : ℝ // 0 < x}) RankTwo.rankTwoSpace
        (Chaotic.of false) _).symm).trans ?_
      exact he' _ j
    refine ⟨(hb 0).trans ?_, (hb 1).trans ?_⟩
    · rw [ha 0]
      refine congrArg (fun g : (PositiveTorus.standard 2).positiveFunctions =>
        Real.log ((l.toFun g : {x : ℝ // 0 < x}) : ℝ)) (Subtype.ext ?_)
      exact RankTwo.rankTwoPullback_x0
    · refine (congrArg (fun t : {x : ℝ // 0 < x} => Real.log (t : ℝ))
        (pointsFunctor_rankTwoSpace_x1 l)).trans ?_
      rw [ha 1, ha 0, Real.exp_log (Subtype.prop _)]
      exact Real.log_mul (l.toFun _).2.ne' ((1 : {x : ℝ // 0 < x}) + l.toFun _).2.ne'
  refine ⟨key, contDiff_pi.2 fun j => ?_⟩
  fin_cases j
  · exact (funext fun a => (key a).1) ▸ contDiff_apply ℝ ℝ (0 : Fin 2)
  · exact (funext fun a => (key a).2) ▸ (contDiff_apply ℝ ℝ (1 : Fin 2)).add
      ((contDiff_const.add (contDiff_apply ℝ ℝ (0 : Fin 2)).exp).log
        fun a => (add_pos one_pos (Real.exp_pos _)).ne')

/-- A monomial morphism of tori, as an ensemble map is in each seed, acts on positive real points
by its linear map in logarithmic coordinates.
Catalogue: qt-def-p-points-x-p-of-a-positive-space. -/
theorem exists_mapPos_monomial_logCoordinates {H₁ H₂ : PositiveTorus} (L : H₂.Λ →+ H₁.Λ) :
    ∃ ψ : PositiveMap H₁ H₂, ∀ (l : H₁.Point {x : ℝ // 0 < x}) (v : H₂.Λ),
      Real.log ((PositiveTorus.Point.mapPos ψ l).toFun (H₂.character v) : ℝ) =
        Real.log (l.toFun (H₁.character (L v)) : ℝ) := by
  obtain ⟨ψ, hψ, -⟩ := PositiveMap.existsUnique_character (fun v => H₁.character (L v))
    fun v w => by
      change algebraMap _ _ _ = algebraMap _ _ _ * algebraMap _ _ _
      rw [← map_mul, AddMonoidAlgebra.single_mul_single, mul_one, map_add]
  exact ⟨ψ, fun l v => congrArg (fun g => Real.log ((l.toFun g : {x : ℝ // 0 < x}) : ℝ)) (hψ v)⟩

end PosReal

/-- Tropical points: `X(ℤ^t)` is `ℤⁿ` in the coordinates of every chart, and at such a point the
function `1 + X^v` has the value `max 0 a`, where `a` is the value of `X^v`.
Catalogue: qt-def-p-points-x-p-of-a-positive-space. -/
theorem exists_points_tropical_coordinates (X : PositiveSpace.{0}) {α α₀ : X.G} (f : α ⟶ α₀)
    {n : ℕ} (b : Module.Basis (Fin n) ℤ (X.ψ.obj α).Λ) :
    (∃ e : X.points α₀ (Tropical ℤᵒᵈ) ≃ (Fin n → ℤ),
      ∀ (l : (X.ψ.obj α).Point (Tropical ℤᵒᵈ)) (j : Fin n),
        e (X.ofChart f l) j = RankTwo.coord l (b j)) ∧
      ∀ (l : (X.ψ.obj α).Point (Tropical ℤᵒᵈ)) (v : (X.ψ.obj α).Λ)
        (g : (X.ψ.obj α).positiveFunctions), g.1 = 1 + ((X.ψ.obj α).character v).1 →
        OrderDual.ofDual (Tropical.untrop (l.toFun g)) = max 0 (RankTwo.coord l v) := by
  let ut : Tropical ℤᵒᵈ ≃ ℤ := Tropical.tropEquiv.symm.trans OrderDual.ofDual
  let chart := Equiv.ofBijective _ (ofChart_bijective (P := Tropical ℤᵒᵈ) X f)
  refine ⟨⟨chart.symm.trans ((Equiv.ofBijective _ (point_basis_bijective _ b _)).trans
    (Equiv.arrowCongr (Equiv.refl _) ut)), fun l j => ?_⟩, fun l v g hg => ?_⟩
  · simp only [Equiv.trans_apply]
    rw [show chart.symm (X.ofChart f l) = l from chart.symm_apply_apply l]
    rfl
  · rw [point_toFun_one_add_character l v g hg, Tropical.untrop_add, Tropical.untrop_one]
    rfl

open StandardTorusAtlas in
/-- The functor of points on a transition that does not commute with the inversion of the torus:
from the chart `1` to the chart `2` of the translated charts of `𝔾_m` a point goes to the one
whose coordinate `x` is its old one times its value at the constant `2`.
Catalogue: qt-def-p-points-x-p-of-a-positive-space. -/
theorem pointsFunctor_translationAtlas_map_two {P : Type} [ClusterAlgebra.CoefficientSemifield P]
    (f : (⟨(1 : {c : ℚ // 0 < c})⟩ : translationAtlas.toPositiveSpace.G) ⟶
      ⟨(⟨2, two_pos⟩ : {c : ℚ // 0 < c})⟩)
    (l : (PositiveTorus.standard 1).Point P) (c : (PositiveTorus.standard 1).positiveFunctions)
    (hc : c.1 = algebraMap (𝕃 1) (torusScheme ℚ (Fin 1 →₀ ℤ)).functionField (.single 0 2)) :
    PositiveTorus.Point.toFun ((translationAtlas.toPositiveSpace.pointsFunctor P).map f l)
        ((PositiveTorus.standard 1).character (Finsupp.single 0 1)) =
      l.toFun c * l.toFun ((PositiveTorus.standard 1).character (Finsupp.single 0 1)) := by
  refine PositiveTorus.Point.map_mul' l c _ _ ?_
  refine (toPositiveSpace_translationAtlas_map_two f).1.trans ?_
  rw [hc]
  refine (congrArg (algebraMap (𝕃 1) (torusScheme ℚ (Fin 1 →₀ ℤ)).functionField) ?_).trans
    (map_mul _ _ _)
  exact ((AddMonoidAlgebra.single_mul_single _ _ _ _).trans (by rw [zero_add, mul_one])).symm

end PositiveSpaceSanity
