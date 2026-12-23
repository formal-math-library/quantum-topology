import Canon.Skein.Hecke.Category
import Canon.Lemmas.Hecke.PermBraid
import Canon.Lemmas.Hecke.SemionValue
import Canon.Lemmas.Hecke.SymmetriserWord
import Canon.Lemmas.Homfly.SkeinAlgebra
import Canon.TensorCat.QuotientBraided.Sanity
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Tests for the Hecke category

* The relations of the source hold between classes: crossing, kinks, circle, both coupon
  relations; braiding, twist, duality, closure and pairing are those of the graphs.
* Every special ribbon graph keeps the number of points, counted with sign, modulo `N`; so there
  is no morphism but `0` from one point to none for `N ≥ 2`.
* The coupon relation does not depend on the reduced words, and the braids on `n` upward bands
  represent the skein algebra of the braid group.
* At `N = 2` and `N = 3`, level one, the category does not collapse; at `N = 3` the graph invariant
  of the pointed ribbon category with three invertible objects factors through it, the crossing
  is neither the identity nor its own inverse, and the coupons do not vanish.
-/

noncomputable section

namespace Homfly.HeckeCategory.Test

open CategoryTheory MonoidalCategory RibbonDiagramB HeckeAlgebra

universe w

variable {k : Type w} [Field k] (x : kˣ) (N : ℕ)

theorem map_relator_eq_zero {X Y : FreeLinear k (SpecialGraphCat N)} {f : X ⟶ Y}
    (h : ⟨X, Y, f⟩ ∈ heckeRelators x N) : (heckeIdeal x N).quotientFunctor.map f = 0 :=
  ((heckeIdeal x N).quotientFunctor_map_eq_zero_iff f).2 <| by
    simp only [heckeIdeal]
    exact TensorIdeal.subset_generate _ X Y h

/-- The crossing relation `x L₊ − x⁻¹ L₋ = (x^N − x^{-N}) L₀` of upward bands. -/
theorem mk_crossing :
    (x : k) • mk x N (β_ (positivePoint N) (positivePoint N)).hom -
        (↑x⁻¹ : k) • mk x N (β_ (positivePoint N) (positivePoint N)).inv =
      ((x : k) ^ N - ((x : k) ^ N)⁻¹) • 𝟙 (obj x N (twoPoints N)) := by
  have h := map_relator_eq_zero x N (Or.inl rfl)
  rw [Functor.map_sub, Functor.map_sub, Functor.map_smul, Functor.map_smul, Functor.map_smul,
    CategoryTheory.Functor.map_id, sub_eq_zero] at h
  exact h

/-- A positive kink is `x^(N²-1)` times the straight band. -/
theorem twist_point :
    (twist x N).hom.app (obj x N (positivePoint N)) =
      ((x ^ ((N : ℤ) ^ 2 - 1) : kˣ) : k) • 𝟙 (obj x N (positivePoint N)) := by
  have h := map_relator_eq_zero x N (Or.inr (Or.inl rfl))
  rw [Functor.map_sub, Functor.map_smul, sub_eq_zero] at h
  exact h.trans (congrArg _ ((heckeIdeal x N).quotientFunctor.map_id _))

/-- A negative kink is `x^(1-N²)` times the straight band. -/
theorem twist_inv_point :
    (twist x N).inv.app (obj x N (positivePoint N)) =
      ((x ^ (1 - (N : ℤ) ^ 2) : kˣ) : k) • 𝟙 (obj x N (positivePoint N)) := by
  have h := map_relator_eq_zero x N (Or.inr (Or.inr (Or.inl rfl)))
  rw [Functor.map_sub, Functor.map_smul, sub_eq_zero] at h
  exact h.trans (congrArg _ ((heckeIdeal x N).quotientFunctor.map_id _))

/-- A split circle counts as `[N]`. -/
theorem mk_circle :
    mk x N (TensorCat.ribbonDim (specialTwist N) (positivePoint N)) =
      quantumInt x N N • 𝟙 (obj x N (𝟙_ (SpecialGraphCat N))) := by
  have h := map_relator_eq_zero x N (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  rw [Functor.map_sub, Functor.map_smul, sub_eq_zero] at h
  exact h.trans (congrArg _ ((heckeIdeal x N).quotientFunctor.map_id _))

/-- Two facing coupons are `g_N`. -/
theorem mk_couponCut :
    mk x N (couponCut N) = (heckeIdeal x N).quotientFunctor.map (symmetriser x N) := by
  have h := map_relator_eq_zero x N (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  rw [Functor.map_sub, sub_eq_zero] at h
  exact h

/-- Each permutation has a reduced word, and whatever reduced words are drawn the symmetriser is the
same, so the choice made in the coupon relations is harmless. -/
theorem symmetriser_eq_of_reducedWords :
    (∀ π : Equiv.Perm (Fin N), ∃ w : List (Fin (N - 1)),
      wordPerm w = π ∧ w.length = permLength π) ∧
    ∀ w : Equiv.Perm (Fin N) → List (Fin (N - 1)),
      (∀ π, wordPerm (w π) = π ∧ (w π).length = permLength π) →
        symmetriser x N = ∑ π, jonesWenzlCoeff x N N π • FreeLinear.single (positiveBraid (w π)) :=
  ⟨exists_word_permLength, fun w hw => symmetriser_eq x w (fun π => (hw π).1) fun π => (hw π).2⟩

/-- Two facing coupons are the combination `g_N` of positive braids of any reduced words. -/
theorem mk_couponCut_of_reducedWords (w : Equiv.Perm (Fin N) → List (Fin (N - 1)))
    (hw : ∀ π, wordPerm (w π) = π ∧ (w π).length = permLength π) :
    mk x N (couponCut N) = ∑ π, jonesWenzlCoeff x N N π • mk x N (positiveBraid (w π)) := by
  rw [mk_couponCut, (symmetriser_eq_of_reducedWords x N).2 w hw, Functor.map_sum]
  exact Finset.sum_congr rfl fun π _ => Functor.map_smul _ _ _

/-- The second coupon relation: the half turn of the first. -/
theorem map_couponReversed :
    (heckeIdeal x N).quotientFunctor.map
      (rightAdjointMate (FreeLinear.single (couponCut N) - symmetriser x N :
        graphObj k (BraidRep.tensorPow (positivePoint N) N) ⟶
          graphObj k (BraidRep.tensorPow (positivePoint N) N))) = 0 :=
  map_relator_eq_zero x N (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))

/-- Composition is stacking of representatives, the tensor product juxtaposition, and the
identity the parallel bands. -/
theorem mk_structure {A B C D : SpecialGraphCat N} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D) :
    mk x N (f ≫ g) = mk x N f ≫ mk x N g ∧ mk x N (𝟙 A) = 𝟙 (obj x N A) ∧
      mk x N (f ⊗ₘ h) = mk x N f ⊗ₘ mk x N h := by
  refine ⟨?_, (congrArg _ (FreeLinear.single_id (k := k) (graphObj k A))).trans
    (CategoryTheory.Functor.map_id _ _), ?_⟩
  · exact (congrArg _ (FreeLinear.single_comp_single (k := k) (X := graphObj k A)
      (Y := graphObj k B) (Z := graphObj k C) f g).symm).trans (Functor.map_comp _ _ _)
  · exact congrArg _ (FreeLinear.tensorHom_single (k := k) (W := graphObj k A) (X := graphObj k B)
      (Y := graphObj k C) (Z := graphObj k D) f h).symm

/-- The braiding is the class of the positive crossing, the twist that of the full turn, and the
dual of `(+)` is `(-)` with the cup and the cap. -/
theorem structure_mk :
    (β_ (obj x N (positivePoint N)) (obj x N (positivePoint N))).hom =
        mk x N (β_ (positivePoint N) (positivePoint N)).hom ∧
      (β_ (positivePoint N) (positivePoint N)).hom.hom =
        Row.mk (RibbonDiagramB.crossing (positivePoint N).obj (positivePoint N).obj) ∧
      ((specialTwist N).hom.app (positivePoint N)).hom =
        Row.mk (RibbonDiagramB.twist (positivePoint N).obj) ∧
      ((positivePoint N)ᘁ : SpecialGraphCat N).obj = FreeMonoidalCategory.of (bandColour, false) ∧
      (η_ (positivePoint N) ((positivePoint N)ᘁ)).hom = Row.mk (RibbonDiagramB.cup bandColour) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The twist is a ribbon structure, so the Hecke category is a ribbon category. -/
theorem isRibbon_twist : TensorCat.IsRibbon (twist x N) :=
  TensorIdeal.Quotient.isRibbon_natIsoId _ _ (FreeLinear.isRibbon_twist
    ⟨fun X Y => WideSubcategory.hom_ext _ (Row.isTwist X.obj Y.obj),
      fun X => WideSubcategory.hom_ext _ (Row.rightAdjointMate_twist X.obj)⟩)

/-- The pairing is the trace of the composite. -/
theorem tracePairing_apply {X Y : HeckeCategory x N} (f : X ⟶ Y) (g : Y ⟶ X) :
    tracePairing X Y f g = closureTrace (f ≫ g) :=
  rfl

theorem mk_whiskerRight {A B : SpecialGraphCat N} (f : A ⟶ B) (C : SpecialGraphCat N) :
    mk x N (f ▷ C) = mk x N f ▷ obj x N C :=
  (congrArg _ (FreeLinear.single_whiskerRight (k := k) (X := graphObj k A) (Y := graphObj k B)
    f (graphObj k C)).symm).trans rfl

theorem mk_whiskerLeft (A : SpecialGraphCat N) {B C : SpecialGraphCat N} (f : B ⟶ C) :
    mk x N (A ◁ f) = obj x N A ◁ mk x N f :=
  (congrArg _ (FreeLinear.whiskerLeft_single (k := k) (graphObj k A) (Y := graphObj k B)
    (Z := graphObj k C) f).symm).trans rfl

theorem mk_comp {A B C : SpecialGraphCat N} (f : A ⟶ B) (g : B ⟶ C) :
    mk x N (f ≫ g) = mk x N f ≫ mk x N g :=
  (mk_structure x N f g (𝟙 C)).1

/-- The crossing relation holds between every two neighbours of `n + 1` upward bands. -/
theorem mk_gen : ∀ (n : ℕ) (i : Fin n),
    (x : k) • mk x N (BraidRep.gen (positivePoint N) n i).hom -
        (↑x⁻¹ : k) • mk x N (BraidRep.gen (positivePoint N) n i).inv =
      ((x : k) ^ N - ((x : k) ^ N)⁻¹) • 𝟙 (obj x N (BraidRep.tensorPow (positivePoint N) (n + 1)))
  | 0, i => i.elim0
  | n + 1, i => by
    have : MonoidalLinear k (HeckeCategory x N) := (heckeIdeal x N).quotientMonoidalLinear
    induction i using Fin.cases with
    | zero =>
      set P := positivePoint N
      set Y := BraidRep.tensorPow P n
      have key : ∀ {A B : HeckeCategory x N} (a : A ⟶ B) (b : B ⟶ A), a ≫ b = 𝟙 A →
          ∀ {u v : B ⟶ B} {c d e : k}, c • u - d • v = e • 𝟙 B →
            c • (a ≫ u ≫ b) - d • (a ≫ v ≫ b) = e • 𝟙 A := by
        intro A B a b hab u v c d e h
        have h2 := congrArg (fun f => a ≫ f ≫ b) h
        simpa [Preadditive.sub_comp, Preadditive.comp_sub, hab] using h2
      have hw : (x : k) • (mk x N (β_ P P).hom ▷ obj x N Y) -
          (↑x⁻¹ : k) • (mk x N (β_ P P).inv ▷ obj x N Y) =
          ((x : k) ^ N - ((x : k) ^ N)⁻¹) • 𝟙 (obj x N (P ⊗ P) ⊗ obj x N Y) := by
        have h := congrArg (· ▷ obj x N Y) (mk_crossing x N)
        simp only [sub_eq_add_neg, MonoidalPreadditive.add_whiskerRight,
          MonoidalLinear.smul_whiskerRight, MonoidalCategory.id_whiskerRight, ← neg_smul] at h ⊢
        exact h
      have h := key (mk x N (α_ P P Y).inv) (mk x N (α_ P P Y).hom)
        (by rw [← mk_comp, Iso.inv_hom_id]; exact (mk_structure x N (𝟙 _) (𝟙 _) (𝟙 _)).2.1) hw
      rw [← mk_whiskerRight, ← mk_whiskerRight, ← mk_comp, ← mk_comp, ← mk_comp, ← mk_comp] at h
      have eh : (BraidRep.gen P (n + 1) 0).hom =
          (α_ P P Y).inv ≫ (β_ P P).hom ▷ Y ≫ (α_ P P Y).hom := rfl
      have ei : (BraidRep.gen P (n + 1) 0).inv =
          (α_ P P Y).inv ≫ (β_ P P).inv ▷ Y ≫ (α_ P P Y).hom :=
        (show _ = ((α_ P P Y).inv ≫ (β_ P P).inv ▷ Y) ≫ (α_ P P Y).hom from rfl).trans
          (Category.assoc _ _ _)
      rw [eh, ei]
      exact h
    | succ j =>
      have h := congrArg (fun f => obj x N (positivePoint N) ◁ f) (mk_gen n j)
      simp only [sub_eq_add_neg, MonoidalPreadditive.whiskerLeft_add,
        MonoidalLinear.whiskerLeft_smul, ← neg_smul, ← mk_whiskerLeft,
        MonoidalCategory.whiskerLeft_id] at h
      simp only [sub_eq_add_neg, ← neg_smul]
      exact h

/-- The braids on `n` upward bands give a map of algebras from the skein algebra of the braid
group, the Hecke algebra with `x σ − x⁻¹ σ⁻¹ = x^N − x^{-N}`, to the endomorphisms. -/
theorem exists_skeinAlgebra_hom (n : ℕ) :
    ∃ φ : Homfly.SkeinAlgebra k (x : k) ((x : k) ^ N - ((x : k) ^ N)⁻¹) n →ₐ[k]
        End (obj x N (BraidRep.tensorPow (positivePoint N) n)),
      ∀ b, φ (Homfly.SkeinAlgebra.ofBraid _ _ b) =
        mk x N (BraidRep.rep (positivePoint N) n b).hom := by
  let f : Braid.BraidGroup n →* End (obj x N (BraidRep.tensorPow (positivePoint N) n)) :=
    { toFun := fun b => mk x N (BraidRep.rep (positivePoint N) n b).hom
      map_one' := by
        rw [map_one]
        exact (mk_structure x N (𝟙 (BraidRep.tensorPow (positivePoint N) n)) (𝟙 _) (𝟙 _)).2.1
      map_mul' := fun a b => by
        rw [map_mul]
        exact mk_comp x N _ _ }
  refine ⟨Homfly.SkeinAlgebra.lift _ _ f fun i => ?_,
    fun b => Homfly.SkeinAlgebra.lift_ofBraid _ _ f _ b⟩
  rcases n with _ | m
  · exact i.elim0
  · have e : BraidRep.rep (positivePoint N) (m + 1) (Braid.BraidGroup.σ i) =
        BraidRep.gen (positivePoint N) m i :=
      Braid.BraidGroup.lift_σ (n := m + 1) (BraidRep.gen (positivePoint N) m)
        (BraidRep.gen_comm _ m) (BraidRep.gen_braid _ m) i
    change (x : k) • mk x N (BraidRep.rep (positivePoint N) (m + 1) (Braid.BraidGroup.σ i)).hom -
      (x : k)⁻¹ • mk x N
        (BraidRep.rep (positivePoint N) (m + 1) (Braid.BraidGroup.σ i)⁻¹).hom = _
    rw [map_inv, e, ← Units.val_inv_eq_inv_val]
    exact mk_gen x N m i

/-- The trace of the identity of one point is the circle, so it is `[N]`. -/
theorem trace_id_point :
    closureTrace (𝟙 (obj x N (positivePoint N))) = quantumInt x N N • 𝟙 (obj x N (𝟙_ _)) := by
  rw [← mk_circle]
  simp only [TensorCat.ribbonDim, TensorCat.ribbonTrace, TensorCat.drinfeldMorphism, quantumTraceB,
    closureTrace, LinearMap.coe_mk, AddHom.coe_mk, mk_comp, mk_whiskerRight, mk_whiskerLeft,
    Category.id_comp]
  rfl

/-- Objects with different rows are different. -/
theorem obj_injective : Function.Injective (obj x N : SpecialGraphCat N → _) :=
  fun _ _ h => congrArg (fun X => (CategoryTheory.Quotient.as X).obj) h

/-! ### Points counted with sign -/

/-- The points of a row counted with their signs. -/
def charge : FreeMonoidalCategory (BandColour × Bool) → ℤ
  | .of a => if a.2 then 1 else -1
  | .unit => 0
  | .tensor X Y => charge X + charge Y

theorem charge_eq_of_struct {X Y : FreeMonoidalCategory (BandColour × Bool)} (s : X ⟶ Y) :
    charge X = charge Y := by
  induction s using Quotient.inductionOn with
  | h s => induction s <;> simp_all [charge, add_assoc]

theorem charge_eq_sum : ∀ X : FreeMonoidalCategory (BandColour × Bool),
    charge X = ((rowSigns X).map fun b => if b then (1 : ℤ) else -1).sum
  | .of a => by simp [charge, rowSigns]
  | .unit => rfl
  | .tensor X Y => by simp [charge, rowSigns, charge_eq_sum X, charge_eq_sum Y]

/-- A special diagram keeps the signed number of points modulo `N`. -/
theorem charge_modEq : {X Y : FreeMonoidalCategory (BandColour × Bool)} →
    (T : RibbonDiagramB BandColour X Y) → IsSpecialDiagram N T → (N : ℤ) ∣ charge Y - charge X
  | _, _, RibbonDiagramB.id X, _ => by simp
  | _, _, RibbonDiagramB.comp f g, h => by
    simpa using dvd_add (charge_modEq g h.2) (charge_modEq f h.1)
  | _, _, RibbonDiagramB.tensor f g, h => by
    simpa [charge, add_sub_add_comm] using dvd_add (charge_modEq f h.1) (charge_modEq g h.2)
  | _, _, RibbonDiagramB.struct s, _ => by simp [charge_eq_of_struct s]
  | _, _, RibbonDiagramB.crossing X Y, _ => by simp [charge, add_comm]
  | _, _, RibbonDiagramB.crossingInv X Y, _ => by simp [charge, add_comm]
  | _, _, RibbonDiagramB.twist X, _ => by simp
  | _, _, RibbonDiagramB.twistInv X, _ => by simp
  | _, _, RibbonDiagramB.cup V, _ => by simp [charge]
  | _, _, RibbonDiagramB.cap V, _ => by simp [charge]
  | _, _, RibbonDiagramB.coupon X Y f, h => by
    rw [charge_eq_sum X, charge_eq_sum Y]
    rcases h with ⟨hX, hY⟩ | ⟨hX, hY⟩ <;> simp [hX, hY]

/-- For `N ≥ 2` the only morphism from one point to no point is `0`. -/
theorem hom_point_unit_eq_zero (hN : 2 ≤ N)
    (f : obj x N (positivePoint N) ⟶ obj x N (𝟙_ (SpecialGraphCat N))) : f = 0 := by
  obtain ⟨g, rfl⟩ := (heckeIdeal x N).quotientFunctor_map_surjective _ _ f
  have hg : g = 0 := by
    refine Finsupp.ext fun a => absurd ?_ (show ¬ (N : ℤ) ∣ -1 by
      rw [dvd_neg, Int.natCast_dvd, Int.natAbs_one, Nat.dvd_one]; omega)
    obtain ⟨T, hT, -⟩ := a.property
    have h : (N : ℤ) ∣ 0 - 1 := charge_modEq N T hT
    simpa using h
  rw [hg, Functor.map_zero]
  rfl

/-- A coupon with a single band is not a special ribbon graph for `N = 2`. -/
theorem not_specialGraphs_pointCoupon :
    ¬ specialGraphs 2 (Row.mk (RibbonDiagramB.coupon (FreeMonoidalCategory.of (bandColour, true))
      FreeMonoidalCategory.unit PUnit.unit)) := by
  rintro ⟨T, hT, -⟩
  have h : ((2 : ℕ) : ℤ) ∣ 0 - 1 := charge_modEq 2 T hT
  norm_num at h

/-- The pairing of the band of one point with itself is the circle, so it is `[N]`. -/
theorem tracePairing_id_point :
    tracePairing (obj x N (positivePoint N)) (obj x N (positivePoint N)) (𝟙 _) (𝟙 _) =
      quantumInt x N N • 𝟙 (obj x N (𝟙_ _)) := by
  rw [tracePairing_apply, Category.id_comp, trace_id_point]

/-! ### The pointed evaluation at `N = 3` -/

section Pointed

variable (c : k) (hc : c ^ 3 = 1)

/-- The power of `c` with an exponent modulo three. -/
def pow3 (a : ZMod 3) : k := c ^ a.val

include hc in
theorem pow3_add (a b : ZMod 3) : pow3 c (a + b) = pow3 c a * pow3 c b := by
  rw [pow3, pow3, pow3, ZMod.val_add, ← pow_add]
  exact (pow_eq_pow_mod _ hc).symm

/-- The signed number of points modulo three. -/
abbrev charge3 (X : FreeMonoidalCategory (BandColour × Bool)) : ZMod 3 := (charge X : ZMod 3)

/-- The value of a diagram in the pointed ribbon category of three objects with braiding `c`. -/
def value : {X Y : FreeMonoidalCategory (BandColour × Bool)} →
    RibbonDiagramB BandColour X Y → k
  | _, _, RibbonDiagramB.comp f g => value f * value g
  | _, _, RibbonDiagramB.tensor f g => value f * value g
  | _, _, RibbonDiagramB.crossing X Y => pow3 c (charge3 X * charge3 Y)
  | _, _, RibbonDiagramB.crossingInv X Y => pow3 c (-(charge3 X * charge3 Y))
  | _, _, RibbonDiagramB.twist X => pow3 c (charge3 X * charge3 X)
  | _, _, RibbonDiagramB.twistInv X => pow3 c (-(charge3 X * charge3 X))
  | _, _, RibbonDiagramB.coupon X Y _ => if charge3 X = charge3 Y then 1 else 0
  | _, _, _ => 1

omit hc in
theorem value_eq_zero_or : {X Y : FreeMonoidalCategory (BandColour × Bool)} →
    (T : RibbonDiagramB BandColour X Y) → value c T = 0 ∨ charge3 X = charge3 Y
  | _, _, RibbonDiagramB.id X => .inr rfl
  | _, _, RibbonDiagramB.comp f g => by
    rcases value_eq_zero_or f with h | h
    · exact .inl (by simp [value, h])
    rcases value_eq_zero_or g with h' | h'
    · exact .inl (by simp [value, h'])
    exact .inr (h.trans h')
  | _, _, RibbonDiagramB.tensor f g => by
    rcases value_eq_zero_or f with h | h
    · exact .inl (by simp [value, h])
    rcases value_eq_zero_or g with h' | h'
    · exact .inl (by simp [value, h'])
    exact .inr (by simp only [charge3, charge, Int.cast_add] at h h' ⊢; rw [h, h'])
  | _, _, RibbonDiagramB.struct s => .inr (by rw [charge3, charge3, charge_eq_of_struct s])
  | _, _, RibbonDiagramB.crossing X Y => .inr (by simp [charge3, charge, add_comm])
  | _, _, RibbonDiagramB.crossingInv X Y => .inr (by simp [charge3, charge, add_comm])
  | _, _, RibbonDiagramB.twist X => .inr rfl
  | _, _, RibbonDiagramB.twistInv X => .inr rfl
  | _, _, RibbonDiagramB.cup V => .inr (by simp [charge3, charge])
  | _, _, RibbonDiagramB.cap V => .inr (by simp [charge3, charge])
  | _, _, RibbonDiagramB.coupon X Y f => by
    by_cases h : charge3 X = charge3 Y
    · exact .inr h
    · exact .inl (by simp [value, h])

theorem pow3_zero : pow3 c 0 = 1 := by simp [pow3]

include hc in
/-- The value is an isotopy invariant. -/
theorem value_isotopic {X Y : FreeMonoidalCategory (BandColour × Bool)}
    {f g : RibbonDiagramB BandColour X Y} (h : IsotopicB f g) : value c f = value c g := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | comp _ _ ih ih' => simp [value, ih, ih']
  | tensor _ _ ih ih' => simp [value, ih, ih']
  | id_comp f => simp [value]
  | comp_id f => simp [value]
  | assoc f g h => simp [value, mul_assoc]
  | tensor_id => simp [value]
  | tensor_comp f₁ g₁ f₂ g₂ => simp [value]; ring
  | struct_id => simp [value]
  | struct_comp => simp [value]
  | struct_tensor => simp [value]
  | alpha_naturality f g h => simp [value, mul_assoc]
  | lambda_naturality f => simp [value]
  | rho_naturality f => simp [value]
  | coupon_struct s f s' =>
    simp [value, charge3, charge_eq_of_struct s, ← charge_eq_of_struct s']
  | crossing_crossingInv => simp [value, ← pow3_add c hc, pow3_zero]
  | crossingInv_crossing => simp [value, ← pow3_add c hc, pow3_zero]
  | crossing_naturality f g =>
    rcases value_eq_zero_or c f with h | h
    · simp [value, h]
    rcases value_eq_zero_or c g with h' | h'
    · simp [value, h']
    simp [value, h, h']
    ring
  | hexagon_forward X Y Z =>
    simp [value, charge3, charge, ← pow3_add c hc, mul_add]
  | hexagon_reverse X Y Z =>
    simp [value, charge3, charge, ← pow3_add c hc, add_mul, add_comm]
  | twist_twistInv => simp [value, ← pow3_add c hc, pow3_zero]
  | twistInv_twist => simp [value, ← pow3_add c hc, pow3_zero]
  | twist_naturality f =>
    rcases value_eq_zero_or c f with h | h
    · simp [value, h]
    simp [value, h, mul_comm]
  | twist_tensor X Y =>
    simp only [value, ← pow3_add c hc, charge3, charge, Int.cast_add]
    congr 1
    ring
  | cup_cap => simp [value]
  | cap_cup => simp [value]
  | twist_cup => simp [value, charge3, charge]

/-- The value of a class. -/
def classValue {X Y : Row BandColour} (f : X ⟶ Y) : k :=
  Quotient.liftOn (s := isotopicSetoid X Y) f (value c) fun _ _ h => value_isotopic c hc h

/-- The linear extension of the value. -/
def linearValue (X Y : FreeLinear k (SpecialGraphCat N)) : (X ⟶ Y) →ₗ[k] k :=
  Finsupp.linearCombination k fun f : X.obj ⟶ Y.obj => classValue c hc f.hom

theorem linearValue_single {X Y : FreeLinear k (SpecialGraphCat N)} (f : X.obj ⟶ Y.obj) :
    linearValue N c hc X Y (FreeLinear.single f) = classValue c hc f.hom :=
  (Finsupp.linearCombination_single k 1 f).trans (one_mul _)

theorem classValue_comp {X Y Z : Row BandColour} (f : X ⟶ Y) (g : Y ⟶ Z) :
    classValue c hc (f ≫ g) = classValue c hc f * classValue c hc g := by
  obtain ⟨f, rfl⟩ := Row.mk_surjective f
  obtain ⟨g, rfl⟩ := Row.mk_surjective g
  rfl

theorem classValue_tensor {X Y X' Y' : Row BandColour} (f : X ⟶ Y) (g : X' ⟶ Y') :
    classValue c hc (f ⊗ₘ g) = classValue c hc f * classValue c hc g := by
  obtain ⟨f, rfl⟩ := Row.mk_surjective f
  obtain ⟨g, rfl⟩ := Row.mk_surjective g
  rfl

theorem classValue_whiskerLeft (Z : Row BandColour) {X Y : Row BandColour} (f : X ⟶ Y) :
    classValue c hc (Z ◁ f) = classValue c hc f := by
  obtain ⟨f, rfl⟩ := Row.mk_surjective f
  exact one_mul _

theorem classValue_whiskerRight {X Y : Row BandColour} (f : X ⟶ Y) (Z : Row BandColour) :
    classValue c hc (f ▷ Z) = classValue c hc f := by
  obtain ⟨f, rfl⟩ := Row.mk_surjective f
  exact mul_one _

theorem linearValue_comp {X Y Z : FreeLinear k (SpecialGraphCat N)} (f : X ⟶ Y) (g : Y ⟶ Z) :
    linearValue N c hc X Z (f ≫ g) = linearValue N c hc X Y f * linearValue N c hc Y Z g := by
  induction f using FreeLinear.hom_induction with
  | hsingle f =>
    induction g using FreeLinear.hom_induction with
    | hsingle g =>
      simp only [FreeLinear.single_comp_single, linearValue_single]
      exact classValue_comp c hc f.hom g.hom
    | _ => simp_all [mul_add, mul_left_comm]
  | _ => simp_all [add_mul, mul_assoc]

theorem linearValue_id (X : FreeLinear k (SpecialGraphCat N)) :
    linearValue N c hc X X (𝟙 X) = 1 :=
  (linearValue_single N c hc (X := X) (Y := X) (𝟙 X.obj)).trans rfl

theorem linearValue_whiskerLeft (X : FreeLinear k (SpecialGraphCat N))
    {Y Z : FreeLinear k (SpecialGraphCat N)} (f : Y ⟶ Z) :
    linearValue N c hc _ _ (X ◁ f) = linearValue N c hc Y Z f := by
  induction f using FreeLinear.hom_induction with
  | hsingle f =>
    simp only [FreeLinear.whiskerLeft_single, linearValue_single]
    exact (classValue_tensor c hc (𝟙 X.obj.obj) f.hom).trans (one_mul _)
  | _ => simp_all

theorem linearValue_whiskerRight {X Y : FreeLinear k (SpecialGraphCat N)} (f : X ⟶ Y)
    (Z : FreeLinear k (SpecialGraphCat N)) :
    linearValue N c hc _ _ (f ▷ Z) = linearValue N c hc X Y f := by
  induction f using FreeLinear.hom_induction with
  | hsingle f =>
    simp only [FreeLinear.single_whiskerRight, linearValue_single]
    exact (classValue_tensor c hc f.hom (𝟙 Z.obj.obj)).trans (mul_one _)
  | _ => simp_all

theorem linearValue_tensor {W X Y Z : FreeLinear k (SpecialGraphCat N)} (f : W ⟶ X) (g : Y ⟶ Z) :
    linearValue N c hc _ _ (f ⊗ₘ g) = linearValue N c hc W X f * linearValue N c hc Y Z g := by
  rw [MonoidalCategory.tensorHom_def, linearValue_comp, linearValue_whiskerRight,
    linearValue_whiskerLeft]

/-- The combinations of value zero. -/
def valueIdeal : TensorIdeal k (FreeLinear k (SpecialGraphCat N)) where
  hom X Y := LinearMap.ker (linearValue N c hc X Y)
  comp_mem {X Y Z α} hα β γ := by
    rw [LinearMap.mem_ker] at hα
    simp [LinearMap.mem_ker, linearValue_comp, hα]
  tensor_mem {X Y Z T α} hα β := by
    rw [LinearMap.mem_ker] at hα
    simp [LinearMap.mem_ker, linearValue_tensor, hα]

end Pointed

variable (hx : (x : k) ^ 12 = -1)

include hx in
theorem pow_eight_cube : ((x : k) ^ 8) ^ 3 = 1 := by
  rw [← pow_mul, show 8 * 3 = 12 * 2 by rfl, pow_mul, hx, neg_one_sq]

theorem value_couponCut (c : k) (hc : c ^ 3 = 1) :
    classValue c hc (couponCut 3).hom = 1 := by
  have e : ((1 + (1 + (1 + 0)) : ℤ) : ZMod 3) = ((0 : ℤ) : ZMod 3) := by decide
  exact (show (if ((1 + (1 + (1 + 0)) : ℤ) : ZMod 3) = ((0 : ℤ) : ZMod 3) then (1 : k) else 0) *
    (if ((0 : ℤ) : ZMod 3) = ((1 + (1 + (1 + 0)) : ℤ) : ZMod 3) then (1 : k) else 0) = 1 by
      rw [if_pos e, if_pos e.symm, one_mul])

theorem value_gen (c : k) (hc : c ^ 3 = 1) : ∀ i : Fin 2,
    classValue c hc (BraidRep.gen (positivePoint 3) 2 i).hom.hom = c := by
  intro i
  have h1 : ∀ a : ZMod 3, a = 1 → pow3 c a = c := fun a ha => by simp [pow3, ha, ZMod.val_one]
  fin_cases i
  · exact (show 1 * (pow3 c (1 : ZMod 3) * 1 * 1) = c by simp [h1])
  · exact (show 1 * (1 * (pow3 c (1 : ZMod 3) * 1 * 1)) = c by simp [h1])

theorem value_positiveBraid (c : k) (hc : c ^ 3 = 1) (w : List (Fin (3 - 1))) :
    classValue c hc (positiveBraid (N := 3) w).hom = c ^ w.length := by
  induction w with
  | nil =>
    have e : positiveBraid (N := 3) [] = 𝟙 _ := by
      simp only [positiveBraid, List.map_nil, List.prod_nil, map_one]
      rfl
    rw [e]
    exact Eq.trans (b := (1 : k)) rfl (pow_zero c).symm
  | cons i w ih =>
    have e : positiveBraid (N := 3) (i :: w) =
        positiveBraid (N := 3) w ≫ (BraidRep.gen (positivePoint 3) 2 i).hom := by
      simp only [positiveBraid, List.map_cons, List.prod_cons, map_mul]
      rw [show BraidRep.rep (positivePoint 3) 3 (Braid.BraidGroup.σ i) =
        BraidRep.gen (positivePoint 3) 2 i from Braid.BraidGroup.lift_σ _
          (BraidRep.gen_comm _ 2) (BraidRep.gen_braid _ 2) i]
      rfl
    rw [e, List.length_cons, pow_succ]
    exact (classValue_comp c hc _ _).trans (congrArg₂ (· * ·) ih (value_gen c hc i))

/-- The six permutations of three letters, by inversions. -/
theorem sum_perm_three (u : k) :
    ∑ π : Equiv.Perm (Fin 3), u ^ permLength π = (1 + u) * (1 + u + u ^ 2) := by
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2,
        Equiv.swap 1 2 * Equiv.swap 0 1, Equiv.swap 0 2} := by decide
  simp only [permLength_eq_invCount, hu]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [show Garside.Perm.invCount (1 : Equiv.Perm (Fin 3)) = 0 by decide,
    show Garside.Perm.invCount (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) = 1 by decide,
    show Garside.Perm.invCount (Equiv.swap 1 2 : Equiv.Perm (Fin 3)) = 1 by decide,
    show Garside.Perm.invCount (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) = 2 by decide,
    show Garside.Perm.invCount (Equiv.swap 1 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) = 2 by decide,
    show Garside.Perm.invCount (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) = 3 by decide]
  ring

variable (h2 : (2 : k) ≠ 0)

include hx h2 in
theorem value_symmetriser :
    linearValue 3 ((x : k) ^ 8) (pow_eight_cube x hx) _ _ (symmetriser x 3) = 1 := by
  set y : k := (x : k) with hy
  have hy0 : y ≠ 0 := x.ne_zero
  have h3 : y ^ 6 + 1 ≠ 0 := by
    intro h
    have h12 : y ^ 12 = 1 := by
      linear_combination (y ^ 6 - 1) * h
    exact h2 (by linear_combination hx - h12)
  simp only [symmetriser, map_sum, map_smul, linearValue_single, value_positiveBraid, smul_eq_mul]
  have hlen : ∀ π : Equiv.Perm (Fin 3), (reducedWord π).length = permLength π := fun π => by
    obtain ⟨w, hw, -⟩ := Garside.Perm.exists_isReduced (m := 2) π
    exact (reducedWord_spec π w hw).1
  simp only [hlen, jonesWenzlCoeff, mul_assoc, ← mul_pow, ← Finset.mul_sum, sum_perm_three,
    quantumFactorial, quantumInt, Finset.prod_range_succ, Finset.prod_range_zero,
    Finset.sum_range_succ, Finset.sum_range_zero, Units.val_zpow_eq_zpow_val, ← hy]
  norm_num [Nat.choose]
  field_simp
  grind

include hx h2 in
theorem relator_mem {X Y : FreeLinear k (SpecialGraphCat 3)} {f : X ⟶ Y}
    (h : ⟨X, Y, f⟩ ∈ heckeRelators x 3) :
    linearValue 3 ((x : k) ^ 8) (pow_eight_cube x hx) X Y f = 0 := by
  have hx0 : (x : k) ≠ 0 := x.ne_zero
  rcases h with h | h | h | h | h | h
  all_goals cases h
  · -- crossing
    simp only [map_sub, map_smul, linearValue_single, linearValue_id, smul_eq_mul]
    change (x : k) * pow3 ((x : k) ^ 8) ((1 : ℤ) * (1 : ℤ) : ZMod 3) -
      (↑x⁻¹ : k) * pow3 ((x : k) ^ 8) (-((1 : ℤ) * (1 : ℤ) : ZMod 3)) - _ * 1 = 0
    have e : ((-1 : ZMod 3)).val = 2 := rfl
    simp [pow3, ZMod.val_one, e]
    field_simp
    grind
  · -- positiveKink
    rw [map_sub, map_smul, linearValue_single, smul_eq_mul]
    erw [linearValue_id]
    change pow3 ((x : k) ^ 8) ((1 : ℤ) * (1 : ℤ) : ZMod 3) - _ * 1 = 0
    simp [pow3, ZMod.val_one]
  · -- negativeKink
    rw [map_sub, map_smul, linearValue_single, smul_eq_mul]
    erw [linearValue_id]
    change pow3 ((x : k) ^ 8) (-((1 : ℤ) * (1 : ℤ) : ZMod 3)) - _ * 1 = 0
    have e : ((-1 : ZMod 3)).val = 2 := rfl
    simp [pow3, e]
    field_simp
    grind
  · -- circle
    simp only [map_sub, map_smul, linearValue_single, linearValue_id, smul_eq_mul]
    have e : classValue ((x : k) ^ 8) (pow_eight_cube x hx)
        (TensorCat.ribbonDim (specialTwist 3) (positivePoint 3)).hom = 1 := by
      simp [TensorCat.ribbonDim, TensorCat.ribbonTrace, TensorCat.drinfeldMorphism, quantumTraceB,
        classValue_comp, classValue_whiskerRight]
      repeat erw [classValue_whiskerLeft]
      repeat erw [classValue_whiskerRight]
      have h1 : ∀ a : ZMod 3, a + -a = 0 := fun a => add_neg_cancel a
      set c : k := (x : k) ^ 8
      have hp : pow3 c (1 : ZMod 3) * pow3 c (-1) = 1 := by
        rw [← pow3_add c (pow_eight_cube x hx), h1, pow3_zero]
      change 1 * (pow3 c 1 * (1 * (1 * ((1 * pow3 c (-(-1)) * (1 * pow3 c (-1))) * (1 * (1 *
        (pow3 c (-1) * (1 * (1 * (1 * (pow3 c 1 * 1 * (pow3 c (-1) * 1)))))))))))) = 1
      simp [hp, mul_comm (pow3 c (-1))]
    rw [e]
    simp only [quantumInt, Finset.sum_range_succ, Finset.sum_range_zero,
      Units.val_zpow_eq_zpow_val]
    norm_num
    field_simp
    grind
  · -- coupon
    rw [map_sub, linearValue_single, value_symmetriser x hx h2]
    exact sub_eq_zero.2 (value_couponCut _ _)
  · -- couponReversed
    have e : linearValue 3 ((x : k) ^ 8) (pow_eight_cube x hx) _ _
        (FreeLinear.single (X := graphObj k (BraidRep.tensorPow (positivePoint 3) 3))
          (Y := graphObj k (BraidRep.tensorPow (positivePoint 3) 3)) (couponCut 3) -
            symmetriser x 3 :
          graphObj k (BraidRep.tensorPow (positivePoint 3) 3) ⟶
            graphObj k (BraidRep.tensorPow (positivePoint 3) 3)) = 0 := by
      rw [map_sub, linearValue_single, value_symmetriser x hx h2]
      exact sub_eq_zero.2 (value_couponCut _ _)
    rw [rightAdjointMate]
    simp only [linearValue_comp, linearValue_whiskerLeft, linearValue_whiskerRight, e, mul_zero,
      zero_mul]

include hx h2 in
/-- A combination of non-zero value is not zero in the Hecke category. -/
theorem map_ne_zero {X Y : FreeLinear k (SpecialGraphCat 3)} (f : X ⟶ Y)
    (h : linearValue 3 ((x : k) ^ 8) (pow_eight_cube x hx) X Y f ≠ 0) :
    (heckeIdeal x 3).quotientFunctor.map f ≠ 0 := fun e =>
  h (TensorIdeal.generate_le (I := valueIdeal 3 _ (pow_eight_cube x hx))
    (fun _ _ _ hg => relator_mem x hx h2 hg) X Y
    (((heckeIdeal x 3).quotientFunctor_map_eq_zero_iff f).1 e))

include hx h2 in
/-- Identities and the two facing coupons are not zero, and, as `x^8 ≠ 1`, the crossing is not
the identity. -/
theorem nondegenerate (h8 : (x : k) ^ 8 ≠ 1) :
    (∀ A : SpecialGraphCat 3, 𝟙 (obj x 3 A) ≠ 0) ∧ mk x 3 (couponCut 3) ≠ 0 ∧
      mk x 3 (β_ (positivePoint 3) (positivePoint 3)).hom ≠ 𝟙 (obj x 3 (twoPoints 3)) := by
  refine ⟨fun A e => map_ne_zero x hx h2 (𝟙 (graphObj k A))
      (by rw [linearValue_id]; exact one_ne_zero)
      ((CategoryTheory.Functor.map_id _ _).trans e),
    map_ne_zero x hx h2 _ ?_, fun e => map_ne_zero x hx h2
      (FreeLinear.single (X := graphObj k (twoPoints 3)) (Y := graphObj k (twoPoints 3))
        (β_ (positivePoint 3) (positivePoint 3)).hom - 𝟙 (graphObj k (twoPoints 3))) ?_ ?_⟩
  · rw [linearValue_single, value_couponCut]
    exact one_ne_zero
  · rw [map_sub, linearValue_single, linearValue_id, sub_ne_zero]
    change pow3 ((x : k) ^ 8) ((1 : ℤ) * (1 : ℤ) : ZMod 3) ≠ 1
    simpa [pow3, ZMod.val_one] using h8
  · rw [Functor.map_sub, CategoryTheory.Functor.map_id]
    exact sub_eq_zero.2 e

/-- The source's example `N = 3`, level one, is such a parameter. -/
theorem andersenUeno_three_one :
    ((andersenUenoParameter 3 1 : ℂˣ) : ℂ) ^ 12 = -1 := by
  rw [andersenUenoParameter, Units.val_mk0, ← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  ring

/-- At `N = 3`, level one, over `ℂ`, no identity of the Hecke category is zero, the coupons do
not vanish and the crossing is not the identity. -/
theorem nondegenerate_andersenUeno :
    (∀ A : SpecialGraphCat 3, 𝟙 (obj (andersenUenoParameter 3 1) 3 A) ≠ 0) ∧
      mk (andersenUenoParameter 3 1) 3 (couponCut 3) ≠ 0 ∧
      mk (andersenUenoParameter 3 1) 3 (β_ (positivePoint 3) (positivePoint 3)).hom ≠
        𝟙 (obj (andersenUenoParameter 3 1) 3 (twoPoints 3)) := by
  refine nondegenerate _ andersenUeno_three_one two_ne_zero ?_
  have h := (Complex.isPrimitiveRoot_exp 3 (by norm_num)).ne_one (by norm_num)
  rw [andersenUenoParameter, Units.val_mk0, ← Complex.exp_nat_mul]
  convert h using 2
  push_cast
  ring

/-- At the source's example `N = 2`, level one, over `ℂ`, no identity of the Hecke category is
zero, the coupons do not vanish and neither the crossing nor the kink is the identity. -/
theorem nondegenerate_andersenUeno_two :
    (∀ A : SpecialGraphCat 2, 𝟙 (obj (andersenUenoParameter 2 1) 2 A) ≠ 0) ∧
      mk (andersenUenoParameter 2 1) 2 (couponCut 2) ≠ 0 ∧
      mk (andersenUenoParameter 2 1) 2 ((specialTwist 2).hom.app (positivePoint 2)) ≠
        𝟙 (obj (andersenUenoParameter 2 1) 2 (positivePoint 2)) ∧
      mk (andersenUenoParameter 2 1) 2 (β_ (positivePoint 2) (positivePoint 2)).hom ≠
        𝟙 (obj (andersenUenoParameter 2 1) 2 (twoPoints 2)) :=
  Semion.nondegenerate_andersenUeno

end Homfly.HeckeCategory.Test

end
