/-
Tests of `RibbonGraphB.CouponLabel`.
-/
import Canon.RibbonGraph.CouponLabel
import Canon.Lemmas.CategoryTheory.DiscreteGroupCat
import Canon.Lemmas.CategoryTheory.OrderedGroupCat
import Canon.Lemmas.RibbonGraph.BaseColour
import Canon.Lemmas.RibbonGraph.Examples
import Canon.Lemmas.QuantumGroup.TypicalDegree
import Canon.Lemmas.QuantumGroup.UnrolledSigma
import Mathlib.Algebra.Order.Group.Int
import Mathlib.GroupTheory.Perm.Fin

/-!
# Tests for the labels of coupons

* The labels of a coupon are the morphisms between the objects carried by its two bases, so that
  a colouring of a ribbon graph is a family of colours of its ribbons together with a label of
  every coupon.
* The labels of the coupon of a corolla are the morphisms
  `V₁^ε₁ ⊗ ⋯ ⊗ Vₙ^εₙ ⟶ W₁^δ₁ ⊗ ⋯ ⊗ Wₘ^δₘ`; parametrising a ribbon the other way changes no label.
* In the category of an ordered abelian group, where there is a morphism `a ⟶ b` exactly when
  `a ≤ b`, a coupon has a label exactly when the object of its bottom base is at most the object
  of its top base: this fixes the direction of a label and the signs of the ribbons.
* In the discrete category of a group, where there is a morphism `g ⟶ h` exactly when `g = h`,
  a coupon has a label exactly when the products of its two bases agree: this fixes the order of
  the factors.
* For the weight modules of the unrolled quantum group of `sl(2)`, the category of the source:
  the identity of `V_α` and the evaluation `V_α^* ⊗ V_α ⟶ ℂ` are labels, and a coupon whose two
  bases carry modules of different degrees has no label but zero.
-/

namespace RibbonGraphB.CouponLabelSanity

open CategoryTheory MonoidalCategory QuantumGroup UnrolledSl2

universe v u

/-! ### Labels and colourings -/

section Colouring

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Link. The labels of a coupon are the morphisms from the object carried by its bottom base to
the object carried by its top base, the objects `RibbonGraphB.baseColour` between which a
colouring of the ribbon graph colours the coupon. -/
theorem couponLabel_eq_hom_baseColour (Γ : RibbonGraphB) (col : Fin Γ.ribbons → C)
    (c : Fin Γ.coupons) :
    CouponLabel Γ col c = (Γ.baseColour col c false ⟶ Γ.baseColour col c true) := by
  rw [Γ.baseColour_false col c, Γ.baseColour_true col c]

/-- Link. A colouring of a ribbon graph is the same as a family of colours of its ribbons
together with a label of every coupon. -/
theorem colouring_bijective (Γ : RibbonGraphB) :
    Function.Bijective fun κ : Colouring C Γ =>
      (⟨κ.ribbon, fun c => cast (couponLabel_eq_hom_baseColour Γ κ.ribbon c).symm (κ.coupon c)⟩ :
        (col : Fin Γ.ribbons → C) × ∀ c, CouponLabel Γ col c) := by
  refine ⟨fun κ κ' h => ?_, fun p => ⟨⟨p.1, fun c =>
    cast (couponLabel_eq_hom_baseColour Γ p.1 c) (p.2 c)⟩, ?_⟩⟩
  · obtain ⟨col, f⟩ := κ
    obtain ⟨col', f'⟩ := κ'
    obtain rfl : col = col' := congrArg Sigma.fst h
    have h2 := eq_of_heq (Sigma.mk.inj h).2
    congr 1
    funext c
    exact (cast_inj _).1 (congrFun h2 c)
  · refine Sigma.ext rfl (heq_of_eq (funext fun c => ?_))
    exact cast_cast _ _ _

/-- Value, in the form of the source. In the corolla whose ribbons below the coupon have the
colours `V i` and the directions `ε i` and whose ribbons above it have the colours `W j` and the
directions `δ j`, the labels of the coupon are the morphisms from the tensor product of the
objects `V i` for `ε i = +` and `(V i)ᘁ` for `ε i = -` to the tensor product of the objects
`W j` for `δ j = +` and `(W j)ᘁ` for `δ j = -`. -/
theorem couponLabel_corolla {n m : ℕ} (ε : Fin n → Bool) (δ : Fin m → Bool) (V : Fin n → C)
    (W : Fin m → C) :
    CouponLabel (corolla ε δ) (Fin.append V W) (0 : Fin 1) =
      (tensorList (List.ofFn fun i => if ε i then V i else (V i)ᘁ) ⟶
        tensorList (List.ofFn fun j => if δ j then W j else (W j)ᘁ)) := by
  have h1 : ((corolla ε δ).legs (0 : Fin 1) false).map (fun b =>
      if b.2 == (corolla ε δ).dir b.1 then Fin.append V W b.1 else (Fin.append V W b.1)ᘁ) =
      List.ofFn fun i => if ε i then V i else (V i)ᘁ := by
    simp only [corolla, List.ofFn_eq_map, List.map_map, Bool.false_eq_true, if_false]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, Bool.true_beq]
    rw [Fin.append_left, Fin.append_left]
  have h2 : ((corolla ε δ).legs (0 : Fin 1) true).map (fun b =>
      if b.2 != (corolla ε δ).dir b.1 then Fin.append V W b.1 else (Fin.append V W b.1)ᘁ) =
      List.ofFn fun j => if δ j then W j else (W j)ᘁ := by
    simp only [corolla, List.ofFn_eq_map, List.map_map, if_true]
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply, Bool.false_bne]
    rw [Fin.append_right, Fin.append_right]
  unfold CouponLabel
  rw [h1, h2]

/-- Property. Parametrising a ribbon the other way, which exchanges its bases and its two
directions, changes the labels of no coupon. -/
theorem couponLabel_turnRibbon (Γ : RibbonGraphB) (r : Fin Γ.ribbons) (col : Fin Γ.ribbons → C)
    (c : Fin Γ.coupons) : CouponLabel (Γ.turnRibbon r) col c = CouponLabel Γ col c := by
  rw [couponLabel_eq_hom_baseColour, couponLabel_eq_hom_baseColour,
    Γ.turnRibbon_baseColour r col c false, Γ.turnRibbon_baseColour r col c true]

end Colouring

/-! ### The direction of a label and the signs of the ribbons -/

section Ordered

variable {G : Type u} [AddCommGroup G] [PartialOrder G] [IsOrderedAddMonoid G]

/-- Value. In the category of an ordered abelian group, the coupon of `sampleGraph`, with a
ribbon of colour `b` directed upwards below it and a ribbon of colour `c` directed downwards
above it, has a label exactly when `b ≤ -c`: a label goes from the object of the bottom base to
the object of the top base, and the ribbon directed downwards contributes the dual. -/
theorem nonempty_couponLabel_sampleGraph_iff (a b c : G) :
    Nonempty (CouponLabel sampleGraph (![⟨a⟩, ⟨b⟩, ⟨c⟩] : Fin 3 → OrderedGroupCat G)
      (0 : Fin 1)) ↔ b ≤ -c :=
  ⟨fun ⟨f⟩ => OrderedGroupCat.le_of_hom f, fun h => ⟨OrderedGroupCat.homOfLE h⟩⟩

/-- Value. In the category of an ordered abelian group, the coupon of the corolla with two
ribbons below it, of colours `a` and `b`, the first directed upwards and the second downwards,
and one ribbon above it, of colour `c` and directed upwards, has a label exactly when
`a - b ≤ c`. -/
theorem nonempty_couponLabel_corolla_iff (a b c : G) :
    Nonempty (CouponLabel (corolla ![true, false] ![true])
      (Fin.append ![(⟨a⟩ : OrderedGroupCat G), ⟨b⟩] ![⟨c⟩]) (0 : Fin 1)) ↔ a - b ≤ c := by
  rw [couponLabel_corolla, sub_eq_add_neg]
  exact ⟨fun ⟨f⟩ => OrderedGroupCat.le_of_hom f, fun h => ⟨OrderedGroupCat.homOfLE h⟩⟩

/-- Example. In the category of an ordered abelian group the coupon of `hookGraph`, whose ribbon
leaves the bottom base downwards and comes back upwards, has a label for every colour `a` of the
ribbon: the bottom base carries `-a + a` and the top base, to which nothing is attached, the
unit `0`. -/
theorem nonempty_couponLabel_hookGraph (a : G) :
    Nonempty (CouponLabel hookGraph (fun _ => (⟨a⟩ : OrderedGroupCat G)) (0 : Fin 1)) :=
  ⟨ε_ (⟨a⟩ : OrderedGroupCat G) (⟨a⟩ : OrderedGroupCat G)ᘁ⟩

end Ordered

/-- Non-example. In the category of the ordered group of integers the coupon of `sampleGraph`
has no label when the ribbon below it has the colour `1` and the ribbon above it the colour `0`:
there is no morphism from `1` to `-0`. -/
theorem isEmpty_couponLabel_sampleGraph :
    IsEmpty (CouponLabel sampleGraph (![⟨0⟩, ⟨1⟩, ⟨0⟩] : Fin 3 → OrderedGroupCat ℤ)
      (0 : Fin 1)) := by
  rw [← not_nonempty_iff, nonempty_couponLabel_sampleGraph_iff]
  decide

/-! ### The order of the factors -/

section Discrete

variable {G : Type u} [Group G]

/-- Value. In the discrete category of a group, the coupon of the corolla with two ribbons below
it, of colours `g` and `h`, the first directed upwards and the second downwards, and one ribbon
above it, of colour `k` and directed upwards, has a label exactly when `g * h⁻¹ = k`: the colours
of the ribbons attached to the bottom base are multiplied in the order of attachment. -/
theorem nonempty_couponLabel_corolla_discrete_iff (g h k : G) :
    Nonempty (CouponLabel (corolla ![true, false] ![true])
      (Fin.append ![(⟨g⟩ : DiscreteGroupCat G), ⟨h⟩] ![⟨k⟩]) (0 : Fin 1)) ↔ g * h⁻¹ = k := by
  rw [couponLabel_corolla]
  exact DiscreteGroupCat.nonempty_hom_iff _ _

/-- Value. In the discrete category of a group, the coupon of the corolla with one ribbon below
it, of colour `g` and directed upwards, and two ribbons above it, of colours `h` and `k`, the
first directed downwards and the second upwards, has a label exactly when `g = h⁻¹ * k`: the
colours of the ribbons attached to the top base are multiplied in the order of attachment. -/
theorem nonempty_couponLabel_corolla_discrete_iff' (g h k : G) :
    Nonempty (CouponLabel (corolla ![true] ![false, true])
      (Fin.append ![(⟨g⟩ : DiscreteGroupCat G)] ![⟨h⟩, ⟨k⟩]) (0 : Fin 1)) ↔ g = h⁻¹ * k := by
  rw [couponLabel_corolla]
  exact DiscreteGroupCat.nonempty_hom_iff _ _

end Discrete

/-- Non-example. In the discrete category of the group of permutations of three letters, with
`s` the transposition of `0` and `1` and `t` that of `1` and `2`, the coupon with two ribbons of
colours `t` and `s` below it and a ribbon of colour `s * t` above it, all directed upwards, has
no label: the bottom base carries `t * s`, which is not `s * t`. -/
theorem isEmpty_couponLabel_corolla_perm :
    IsEmpty (CouponLabel (corolla ![true, true] ![true])
      (Fin.append ![(⟨Equiv.swap 1 2⟩ : DiscreteGroupCat (Equiv.Perm (Fin 3))), ⟨Equiv.swap 0 1⟩]
        ![⟨Equiv.swap 0 1 * Equiv.swap 1 2⟩]) (0 : Fin 1)) := by
  rw [← not_nonempty_iff, couponLabel_corolla]
  intro ⟨f⟩
  exact absurd (DiscreteGroupCat.eq_of_hom f) (by decide)

/-! ### Weight modules of the unrolled quantum group of `sl(2)` -/

section Weight

variable (r : ℕ) [NeZero r]

/-- Example. For the weight modules of the unrolled quantum group of `sl(2)`, the identity of
the module `V_α` is a label of the coupon of the corolla with one ribbon below and one ribbon
above the coupon, both directed upwards and coloured by `V_α`. -/
theorem exists_couponLabel_corolla_typicalModule (α : ℂ) :
    ∃ f : CouponLabel (corolla ![true] ![true])
        (Fin.append ![typicalModule r α] ![typicalModule r α]) (0 : Fin 1),
      Arrow.mk f = Arrow.mk (𝟙 (typicalModule r α)) :=
  ⟨𝟙 (typicalModule r α), rfl⟩

/-- Example. For the weight modules of the unrolled quantum group of `sl(2)`, the evaluation
`V_α^* ⊗ V_α ⟶ ℂ`, `φ ⊗ v ↦ φ v`, is a label of the coupon of `hookGraph` with its ribbon
coloured by `V_α`, and it is not zero. -/
theorem couponLabel_hookGraph_typicalModule_ne_zero (α : ℂ) :
    ∃ f : CouponLabel hookGraph (fun _ => typicalModule r α) (0 : Fin 1),
      f = ε_ (typicalModule r α) (typicalModule r α)ᘁ ∧ f ≠ 0 := by
  refine ⟨ε_ (typicalModule r α) (typicalModule r α)ᘁ, rfl, fun h => ?_⟩
  have h1 := congrArg (fun g : ((typicalModule r α)ᘁ ⊗ typicalModule r α ⟶
      𝟙_ (WeightModuleB r)) => g.hom.1
        ((LinearMap.proj (⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩ : Fin r) :
          Module.Dual ℂ (Fin r → ℂ)) ⊗ₜ[ℂ]
          (Pi.single (⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩ : Fin r) 1 : Fin r → ℂ))) h
  change TensorProduct.lift LinearMap.id (_ ⊗ₜ[ℂ] _) = (0 : ℂ) at h1
  simp at h1

/-- Property. For the weight modules of the unrolled quantum group of `sl(2)`, which are graded
by `ℂ/2ℤ`, a coupon whose bottom base carries a module of degree `g` and whose top base carries
a module of another degree `h` has no label but zero. -/
theorem couponLabel_eq_zero_of_hasDegree_ne (Γ : RibbonGraphB)
    (col : Fin Γ.ribbons → WeightModuleB r) (c : Fin Γ.coupons)
    {g h : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hg : WeightModuleB.hasDegree r g (Γ.baseColour col c false))
    (hh : WeightModuleB.hasDegree r h (Γ.baseColour col c true)) (hgh : g ≠ h)
    (f : CouponLabel Γ col c) : f = 0 := by
  rw [Γ.baseColour_false col c] at hg
  rw [Γ.baseColour_true col c] at hh
  exact WeightModuleB.eq_zero_of_hasDegree_of_ne hg hh hgh f

/-- Non-example. The coupon of `sampleGraph`, with a ribbon coloured by `V_α` directed upwards
below it and a ribbon coloured by `V_β` directed downwards above it, has no label but zero, so
that any two of its labels are equal, unless `α + β` is an even integer: the bottom base carries
`V_α`, of degree `α + r - 1`, and the top base the dual of `V_β`, of degree `-(β + r - 1)`. -/
theorem subsingleton_couponLabel_sampleGraph_typicalModule (X : WeightModuleB r) (α β : ℂ)
    (hαβ : ∀ k : ℤ, α + β ≠ 2 * k) :
    Subsingleton
      (CouponLabel sampleGraph ![X, typicalModule r α, typicalModule r β] (0 : Fin 1)) := by
  refine ⟨fun f g => ?_⟩
  have hne : (((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) ≠
      -((β + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
    intro h
    rw [← QuotientAddGroup.mk_neg, QuotientAddGroup.eq] at h
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 h
    rw [zsmul_eq_mul] at hk
    refine hαβ (-k - (r - 1)) ?_
    push_cast
    linear_combination hk
  have h0 : ∀ f : typicalModule r α ⟶ (typicalModule r β)ᘁ, f = 0 := fun f =>
    WeightModuleB.eq_zero_of_hasDegree_of_ne ((hasDegree_typicalModule_iff r α _).2 rfl)
      (WeightModuleB.hasDegree_dual ((hasDegree_typicalModule_iff r β _).2 rfl)) hne f
  exact (h0 f).trans (h0 g).symm

end Weight

end RibbonGraphB.CouponLabelSanity
