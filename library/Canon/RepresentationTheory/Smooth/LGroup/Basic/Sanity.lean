import Canon.RepresentationTheory.Smooth.LGroup.Basic
import Canon.NumberTheory.Automorphic.JacquetLanglands.Local.Admissible
import Canon.RepresentationTheory.Smooth.Contragredient
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

open CategoryTheory TensorProduct Multiplicative

noncomputable section

namespace LGroupBasicSanity

/-- `ℤˣ = {±1}` with the indiscrete topology. -/
def IndiscreteSign : Type := ℤˣ

instance : CommGroup IndiscreteSign := inferInstanceAs (CommGroup ℤˣ)

instance : TopologicalSpace IndiscreteSign := ⊤

instance : IsTopologicalGroup IndiscreteSign where
  continuous_mul := continuous_top
  continuous_inv := continuous_top

/-- `ℤˣ = {±1}`; a set is open iff it contains `1` only when it is everything. -/
def SierpinskiSign : Type := ℤˣ

instance : CommGroup SierpinskiSign := inferInstanceAs (CommGroup ℤˣ)

instance : TopologicalSpace SierpinskiSign where
  IsOpen s := (1 : ℤˣ) ∈ s → s = Set.univ
  isOpen_univ _ := rfl
  isOpen_inter s t hs ht h := by rw [hs h.1, ht h.2, Set.univ_inter]
  isOpen_sUnion S hS := fun ⟨t, ht, h1⟩ =>
    Set.eq_univ_of_univ_subset (hS t ht h1 ▸ Set.subset_sUnion_of_mem ht)

/-- The element `-1` of `SierpinskiSign`. -/
def s : SierpinskiSign := (-1 : ℤˣ)

/-- The sign representation: `u ∈ {±1}` acts on `V` by the scalar `u`. -/
def signRep (V : Type) [AddCommGroup V] [Module ℂ V] : Representation ℂ SierpinskiSign V :=
  (algebraMap ℂ (Module.End ℂ V)).toMonoidHom.comp
    ((Int.castRingHom ℂ).toMonoidHom.comp (Units.coeHom ℤ : SierpinskiSign →* ℤ))

/-- The character `n ↦ 2ⁿ` of `Multiplicative ℤ` (discrete) on `ℂ`. -/
def twoPow : Representation ℂ (Multiplicative ℤ) ℂ :=
  (Representation.trivial ℂ (Multiplicative ℤ) ℂ).twist (zpowersHom ℂˣ (Units.mk0 2 two_ne_zero))

/-- `twoPow` as an object of `Alg (Multiplicative ℤ)`: every vector is fixed by the open `⊥`. -/
def twoPowSmooth : SmoothRep (Multiplicative ℤ) :=
  ⟨Rep.of twoPow, fun _ => ⟨⊥, isOpen_discrete _, fun g hg => by
    rw [Subgroup.mem_bot.1 hg, MonoidHom.map_one]; rfl⟩⟩

/-- The trivial representation of `Multiplicative ℤ` on `ℂ` as an object of `Alg`. -/
def trivialSmooth : SmoothRep (Multiplicative ℤ) :=
  ⟨Rep.of (Representation.trivial ℂ (Multiplicative ℤ) ℂ),
    fun _ => ⟨⊤, isOpen_univ, fun _ _ => rfl⟩⟩

/-- The inversion `n ↦ -n` of the discrete group `Multiplicative ℤ`. -/
def negEquiv : Multiplicative ℤ ≃ₜ* Multiplicative ℤ :=
  { MulEquiv.inv (Multiplicative ℤ) with
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology }

theorem signRep_s (V : Type) [AddCommGroup V] [Module ℂ V] (v : V) : signRep V s v = -v := by
  show (((((-1 : ℤˣ) : ℤ)) : ℂ)) • v = -v
  simp

theorem s_inv : s⁻¹ = s := Int.units_inv_eq_self _

theorem mem_of_isOpen (K : Subgroup SierpinskiSign) (hK : IsOpen (K : Set SierpinskiSign))
    (g : SierpinskiSign) : g ∈ K := by
  have h : (K : Set SierpinskiSign) = Set.univ := hK K.one_mem
  exact (h ▸ Set.mem_univ g : g ∈ (K : Set SierpinskiSign))

theorem twoPow_apply (n : Multiplicative ℤ) (z : ℂ) : twoPow n z = (2 : ℂ) ^ n.toAdd * z := by
  simp [twoPow, Units.val_zpow_eq_zpow_val]

/-- Every representation of a group on `ℂ` is irreducible (`Submodule ℂ ℂ` is `{⊥, ⊤}`). -/
theorem isIrreducible_complex {G : Type*} [Group G] (ρ : Representation ℂ G ℂ) :
    ρ.IsIrreducible where
  exists_pair_ne := ⟨⊥, ⊤, fun h => by
    have h2 : (⊥ : Submodule ℂ ℂ) = ⊤ := congrArg Subrepresentation.toSubmodule h
    exact bot_ne_top h2⟩
  eq_bot_or_eq_top W := by
    rcases eq_bot_or_eq_top W.toSubmodule with h | h
    · exact Or.inl (Subrepresentation.toSubmodule_injective h)
    · exact Or.inr (Subrepresentation.toSubmodule_injective h)

/-- `twoPow` as an object of `Irr (Multiplicative ℤ)`. -/
def twoPowIrr : SmoothRep.Irr (Multiplicative ℤ) := ⟨twoPowSmooth, isIrreducible_complex _⟩

/-- The trivial one-dimensional representation as an object of `Irr (Multiplicative ℤ)`. -/
def trivialIrr : SmoothRep.Irr (Multiplicative ℤ) := ⟨trivialSmooth, isIrreducible_complex _⟩

/-- The p-adic group `(ℤ_p, +)` is an l-group (compact, totally disconnected).
Catalogue: nt-def-locally-profinite-group. -/
theorem padicInt_isLocallyProfiniteGroup (p : ℕ) [Fact p.Prime] :
    IsLocallyProfiniteGroup (Multiplicative ℤ_[p]) :=
  { toIsTopologicalGroup := inferInstance
    toT2Space := inferInstanceAs (T2Space ℤ_[p])
    exists_compact_open_subgroup_subset := fun U hU => by
      obtain ⟨V, hVU, hVo, h1⟩ := mem_nhds_iff.1 hU
      obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hVo h1
      exact ⟨H.toSubgroup, H.toOpenSubgroup.isClosed.isCompact, H.toOpenSubgroup.isOpen,
        hH.trans hVU⟩ }

/-- Inhabitant: `(ℤ_2, +)` is an l-group.
Catalogue: nt-def-locally-profinite-group. -/
theorem padicIntTwo_isLocallyProfiniteGroup : IsLocallyProfiniteGroup (Multiplicative ℤ_[2]) :=
  padicInt_isLocallyProfiniteGroup 2

/-- Degenerate case: every discrete group (the trivial group, `ℤ`) is an l-group, `⊥` being a
compact open subgroup inside every neighbourhood of `1`.
Catalogue: nt-def-locally-profinite-group. -/
theorem isLocallyProfiniteGroup_of_discrete (G : Type*) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] : IsLocallyProfiniteGroup G :=
  { toIsTopologicalGroup :=
      { continuous_mul := continuous_of_discreteTopology
        continuous_inv := continuous_of_discreteTopology }
    exists_compact_open_subgroup_subset := fun U hU =>
      ⟨⊥, by rw [Subgroup.coe_bot]; exact isCompact_singleton, isOpen_discrete _,
        by rw [Subgroup.coe_bot]; exact Set.singleton_subset_iff.2 (mem_of_mem_nhds hU)⟩ }

/-- Non-instance: the indiscrete `{±1}` is a topological group with `⊤` a compact open subgroup
in every neighbourhood of `1`, but it is not Hausdorff, so not an l-group.
Catalogue: nt-def-locally-profinite-group. -/
theorem not_isLocallyProfiniteGroup_indiscreteSign : ¬ IsLocallyProfiniteGroup IndiscreteSign := by
  intro h
  have : T2Space IndiscreteSign := h.toT2Space
  have hins : Inseparable (1 : IndiscreteSign) ((-1 : ℤˣ) : IndiscreteSign) :=
    inseparable_iff_forall_isOpen.2 fun u hu => by
      rcases (TopologicalSpace.isOpen_top_iff u).1 hu with rfl | rfl
      · exact ⟨False.elim, False.elim⟩
      · exact ⟨fun _ => trivial, fun _ => trivial⟩
  have h2 : (1 : ℤˣ) = -1 := hins.eq
  exact absurd (congrArg Units.val h2) (by decide)

/-- Agreement: a `G`-module is Mathlib's `Representation`; on the left regular `G`-module `ℂ[G]`
the element `g` sends the basis vector `δ_1` to `δ_g`.
Catalogue: nt-def-representation-of-an-l-group-g-module. -/
theorem representation_ofMulAction_single (G : Type*) [Group G] (g : G) :
    Representation.ofMulAction ℂ G G g (MonoidAlgebra.single 1 1) = MonoidAlgebra.single g 1 := by
  simp

/-- In the sign representation of `SierpinskiSign` the vector `1` is fixed by the closed
subgroup `⊥` but by no open subgroup, so it is not smooth.
Catalogue: nt-def-space-of-smooth-vectors. -/
theorem one_not_mem_signRep_smoothSubmodule : (1 : ℂ) ∉ (signRep ℂ).smoothSubmodule :=
  fun ⟨K, hK, h⟩ => by
    have := h s (mem_of_isOpen K hK s)
    rw [signRep_s] at this
    norm_num at this

/-- For the discrete group `ℤ`, the vector `1` of `twoPow` is smooth (fixed by `⊥`).
Catalogue: nt-def-space-of-smooth-vectors. -/
theorem one_mem_twoPow_smoothSubmodule : (1 : ℂ) ∈ twoPow.smoothSubmodule :=
  ⟨⊥, isOpen_discrete _, fun g hg => by rw [Subgroup.mem_bot.1 hg, MonoidHom.map_one]; rfl⟩

/-- Characterisation: `ρ` is smooth (Canon's `IsSmooth`) iff `E_alg = E`.
Catalogue: nt-def-space-of-smooth-vectors. Catalogue: nt-def-smooth-representation. -/
theorem isSmooth_iff_smoothSubmodule_eq_top {G V : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) :
    ρ.IsSmooth ↔ ρ.smoothSubmodule = ⊤ := by
  refine ⟨fun h => eq_top_iff.2 fun v _ => h v, fun h v => ?_⟩
  have hv : v ∈ ρ.smoothSubmodule := h ▸ Submodule.mem_top
  exact hv

/-- Agreement: over a field, `E_alg` is the Jacquet–Langlands module's `smoothVectors` (the same
carrier, fixed by an open subgroup).
Catalogue: nt-def-space-of-smooth-vectors. -/
theorem smoothSubmodule_eq_smoothVectors {k G V : Type*} [Field k] [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V) :
    ρ.smoothSubmodule = ρ.smoothVectors := rfl

/-- `π_alg` of `twoPow` sends the smooth vector `1` to `2` under `n = 1`.
Catalogue: nt-def-space-of-smooth-vectors. -/
theorem twoPow_smoothPart_apply :
    (twoPow.smoothPart (ofAdd 1) ⟨1, one_mem_twoPow_smoothSubmodule⟩ : ℂ) = 2 := by
  show twoPow (ofAdd 1) 1 = 2
  rw [twoPow_apply]; simp

/-- Agreement: `π_alg` is Mathlib's `subrepresentation` of `π` on `E_alg`.
Catalogue: nt-def-space-of-smooth-vectors. -/
theorem smoothPart_apply_eq_subrepresentation {G V : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (g : G)
    (v : ρ.smoothSubmodule) :
    ρ.smoothPart g v = Representation.subrepresentation ρ ρ.smoothSubmodule
      (fun h w hw => (ρ.smoothPart h ⟨w, hw⟩).2) g v := rfl

/-- Characterisation: `π_alg` is smooth, i.e. lies in `Alg G`.
Catalogue: nt-def-space-of-smooth-vectors. -/
theorem smoothPart_isSmooth {G V : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) : ρ.smoothPart.IsSmooth :=
  fun ⟨_, K, hK, hv⟩ => ⟨K, hK, fun g hg => Subtype.ext (hv g hg)⟩

/-- The identity form is a smooth vector of the dual of `twoPow`. -/
theorem id_mem_twoPow_dual_smoothSubmodule :
    (LinearMap.id : Module.Dual ℂ ℂ) ∈ (Representation.dual twoPow).smoothSubmodule :=
  ⟨⊥, isOpen_discrete _, fun g hg => by rw [Subgroup.mem_bot.1 hg, MonoidHom.map_one]; rfl⟩

/-- `π̃(g) ξ* = ξ* ∘ π(g⁻¹)`; for `twoPow`, `(π̃(1) id)(1) = 2⁻¹` (the inverse, not `2`).
Catalogue: nt-def-contragredient-smooth-dual-representation. -/
theorem twoPow_smoothContragredient_apply :
    ((twoPow.smoothContragredient (ofAdd 1) ⟨LinearMap.id, id_mem_twoPow_dual_smoothSubmodule⟩ :
      Module.Dual ℂ ℂ)) 1 = 2⁻¹ := by
  show twoPow (ofAdd 1)⁻¹ 1 = 2⁻¹
  rw [twoPow_apply]; simp

/-- Test (the node's): every linear form on the trivial `ℂ` is smooth, and the contragredient of
the trivial one-dimensional representation acts trivially.
Catalogue: nt-def-contragredient-smooth-dual-representation. -/
theorem trivial_smoothContragredient {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G] :
    (Representation.dual (Representation.trivial ℂ G ℂ)).smoothSubmodule = ⊤ ∧
      ∀ g l, (Representation.trivial ℂ G ℂ).smoothContragredient g l = l :=
  ⟨eq_top_iff.2 fun _ _ => ⟨⊤, isOpen_univ, fun _ _ => LinearMap.ext fun _ => rfl⟩,
    fun _ _ => Subtype.ext (LinearMap.ext fun _ => rfl)⟩

/-- Non-instance: `Ẽ ≠ E*`; the identity form on the sign representation of `SierpinskiSign` is
not smooth.
Catalogue: nt-def-contragredient-smooth-dual-representation. -/
theorem id_not_mem_dual_signRep_smoothSubmodule :
    (LinearMap.id : Module.Dual ℂ ℂ) ∉ (Representation.dual (signRep ℂ)).smoothSubmodule :=
  fun ⟨K, hK, h⟩ => by
    have := LinearMap.congr_fun (h s (mem_of_isOpen K hK s)) 1
    change signRep ℂ s⁻¹ 1 = 1 at this
    rw [s_inv, signRep_s] at this
    norm_num at this

/-- Agreement: over `ℂ`, `Ẽ = (E*)_alg` is `Representation.smoothDual` of
`Canon.RepresentationTheory.Smooth.Admissible`.
Catalogue: nt-def-contragredient-smooth-dual-representation. -/
theorem dual_smoothSubmodule_eq_smoothDual {G V : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) :
    (Representation.dual ρ).smoothSubmodule = ρ.smoothDual := rfl

/-- Agreement: over a field, `π̃` is the Jacquet–Langlands module's `contragredient` (same carrier
`Ẽ`, same action `ξ* ↦ ξ* ∘ π(g⁻¹)`).
Catalogue: nt-def-contragredient-smooth-dual-representation. -/
theorem smoothContragredient_eq_contragredient {k G V : Type*} [Field k] [Group G]
    [TopologicalSpace G] [ContinuousMul G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) : ρ.smoothContragredient = ρ.contragredient := rfl

/-- Characterisation: `(ρ₁ ⊠ ρ₂)(g₁, g₂)(a ⊗ b) = ρ₁(g₁)a ⊗ ρ₂(g₂)b`.
Catalogue: nt-def-external-tensor-product-of-representations. -/
theorem extTensor_apply_tmul {k G₁ G₂ V₁ V₂ : Type*} [CommSemiring k] [Monoid G₁] [Monoid G₂]
    [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂]
    (ρ₁ : Representation k G₁ V₁) (ρ₂ : Representation k G₂ V₂) (g : G₁ × G₂) (a : V₁) (b : V₂) :
    ρ₁.extTensor ρ₂ g (a ⊗ₜ b) = ρ₁ g.1 a ⊗ₜ ρ₂ g.2 b :=
  TensorProduct.map_tmul _ _ a b

/-- `(twoPow ⊠ twoPow)(0, 1)(1 ⊗ 1) = 1 ⊗ 2`: the second factor acts.
Catalogue: nt-def-external-tensor-product-of-representations. -/
theorem twoPow_extTensor_apply :
    twoPow.extTensor twoPow (1, ofAdd 1) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) = (1 : ℂ) ⊗ₜ[ℂ] (2 : ℂ) := by
  rw [extTensor_apply_tmul, twoPow_apply, twoPow_apply]; simp

/-- Agreement: restricted to the diagonal, `ρ₁ ⊠ ρ₂` is Mathlib's internal `Representation.tprod`.
Catalogue: nt-def-external-tensor-product-of-representations. -/
theorem extTensor_comp_diag {k G V₁ V₂ : Type*} [CommSemiring k] [Monoid G]
    [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂]
    (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂) :
    (ρ₁.extTensor ρ₂).comp ((MonoidHom.id G).prod (MonoidHom.id G)) =
      Representation.tprod ρ₁ ρ₂ :=
  MonoidHom.ext fun _ => rfl

/-- The bifunctor `⊠` on `(twoPow, twoPow)` acts at `(0, 1)` by `1 ⊗ 2`.
Catalogue: nt-def-external-tensor-product-of-representations. -/
theorem extTensor_twoPowSmooth_apply :
    ((SmoothRep.extTensor _ _).obj (twoPowSmooth, twoPowSmooth)).obj.ρ (1, ofAdd 1)
      ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) = (1 : ℂ) ⊗ₜ[ℂ] (2 : ℂ) :=
  twoPow_extTensor_apply

/-- Agreement: on objects the bifunctor `⊠` is `Representation.extTensor`.
Catalogue: nt-def-external-tensor-product-of-representations. -/
theorem extTensor_obj_ρ (G₁ G₂ : Type*) [Group G₁] [TopologicalSpace G₁] [Group G₂]
    [TopologicalSpace G₂] (X : SmoothRep G₁ × SmoothRep G₂) :
    ((SmoothRep.extTensor G₁ G₂).obj X).obj.ρ = X.1.obj.ρ.extTensor X.2.obj.ρ := rfl

/-- Agreement: `⊠` is Mathlib's `ObjectProperty.lift` of the tensor product of the restrictions.
Catalogue: nt-def-external-tensor-product-of-representations. -/
theorem extTensor_eq_lift (G₁ G₂ : Type*) [Group G₁] [TopologicalSpace G₁] [Group G₂]
    [TopologicalSpace G₂] :
    SmoothRep.extTensor G₁ G₂ = ObjectProperty.lift _ ((ObjectProperty.ι _).prod
      (ObjectProperty.ι _) ⋙ (Rep.resFunctor (MonoidHom.fst G₁ G₂)).prod
        (Rep.resFunctor (MonoidHom.snd G₁ G₂)) ⋙ MonoidalCategory.tensor (Rep.{0} ℂ (G₁ × G₂)))
      (fun X => ((SmoothRep.extTensor G₁ G₂).obj X).property) := rfl

/-- Agreement: `Alg G` is Mathlib's full subcategory of `Rep ℂ G` on `IsSmooth`.
Catalogue: nt-def-category-alg-g-of-algebraic-representations-irr-g. -/
theorem smoothRep_eq_fullSubcategory (G : Type*) [Group G] [TopologicalSpace G] :
    SmoothRep G = ObjectProperty.FullSubcategory fun X : Rep.{0} ℂ G => X.ρ.IsSmooth := rfl

/-- The sign representation of `SierpinskiSign` is not an object of `Alg`.
Catalogue: nt-def-category-alg-g-of-algebraic-representations-irr-g. -/
theorem signRep_not_mem_smoothRep :
    ¬ ∃ X : SmoothRep SierpinskiSign, X.obj = Rep.of (signRep ℂ) := by
  rintro ⟨X, hX⟩
  have h := X.property
  rw [hX] at h
  exact one_not_mem_signRep_smoothSubmodule (h 1)

/-- Agreement: `Irr G` is Mathlib's full subcategory of `Alg G` on `IsIrreducible`.
Catalogue: nt-def-category-alg-g-of-algebraic-representations-irr-g. -/
theorem irr_eq_fullSubcategory (G : Type*) [Group G] [TopologicalSpace G] :
    SmoothRep.Irr G = ObjectProperty.FullSubcategory fun X : SmoothRep G => X.obj.ρ.IsIrreducible :=
  rfl

/-- `twoPow` is an object of `Irr ℤ`, acting at `1` by `2`.
Catalogue: nt-def-category-alg-g-of-algebraic-representations-irr-g. -/
theorem twoPowIrr_ρ_apply : twoPowIrr.obj.obj.ρ (ofAdd 1) (1 : ℂ) = (2 : ℂ) := by
  show twoPow (ofAdd 1) 1 = 2
  rw [twoPow_apply]; simp

/-- Non-instance: every object of `Irr G` is nonzero (`0` is not irreducible).
Catalogue: nt-def-category-alg-g-of-algebraic-representations-irr-g. -/
theorem nontrivial_of_irr {G : Type*} [Group G] [TopologicalSpace G] (X : SmoothRep.Irr G) :
    Nontrivial X.obj.obj.V := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  obtain ⟨a, b, hab⟩ := X.property.toNontrivial.exists_pair_ne
  exact hab (Subrepresentation.toSubmodule_injective (Submodule.ext fun v => by
    rw [Subsingleton.elim v 0]; exact iff_of_true (zero_mem _) (zero_mem _)))

/-- The trivial character and `twoPow` give different points of `Irr ℤ` (an isomorphism
would intertwine `1` with multiplication by `2`).
Catalogue: nt-def-category-alg-g-of-algebraic-representations-irr-g. -/
theorem trivialIrr_class_ne_twoPowIrr_class :
    (Quotient.mk _ trivialIrr : SmoothRep.IrrClasses (Multiplicative ℤ)) ≠
      Quotient.mk _ twoPowIrr := by
  intro h
  obtain ⟨e⟩ := Quotient.exact h
  have key : ∀ f g : ℂ →ₗ[ℂ] ℂ, f 1 = twoPow (ofAdd 1) (f 1) → g (f 1) = 1 → False := by
    intro f g h1 h2
    rw [twoPow_apply] at h1
    simp only [toAdd_ofAdd, zpow_one] at h1
    have h0 : f 1 = 0 := by linear_combination -h1
    rw [h0, map_zero] at h2
    exact zero_ne_one h2
  exact key e.hom.hom.hom.hom.toLinearMap e.inv.hom.hom.hom.toLinearMap
    (Rep.hom_comm_apply e.hom.hom.hom (ofAdd (1 : ℤ)) (1 : ℂ))
    (congrArg (fun φ => φ.hom.hom.hom (1 : ℂ)) e.hom_inv_id)

/-- Characterisation: two objects of `Irr G` give the same point of `Irr G` (as a set) iff they
are isomorphic in `Rep ℂ G`; isomorphic objects are identified.
Catalogue: nt-def-category-alg-g-of-algebraic-representations-irr-g. -/
theorem irrClasses_eq_iff (G : Type*) [Group G] [TopologicalSpace G] (X Y : SmoothRep.Irr G) :
    (Quotient.mk _ X : SmoothRep.IrrClasses G) = Quotient.mk _ Y ↔
      Nonempty (X.obj.obj ≅ Y.obj.obj) := by
  refine ⟨fun h => ?_, fun ⟨e⟩ => Quotient.sound ?_⟩
  · obtain ⟨e⟩ := Quotient.exact h
    exact ⟨(ObjectProperty.ι _).mapIso ((ObjectProperty.ι _).mapIso e)⟩
  · exact ⟨(ObjectProperty.isoMk _ (ObjectProperty.isoMk _ e))⟩

/-- Transport of `twoPow` along the inversion of `ℤ` acts at `1` by `2⁻¹`
(`(αρ)(n) = ρ(α⁻¹ n)`).
Catalogue: nt-def-transport-of-representations-along-an-isomorphism-of-l-group. -/
theorem transport_twoPowSmooth_apply :
    ((SmoothRep.transport negEquiv).obj twoPowSmooth).obj.ρ (ofAdd 1) (1 : ℂ) = (2⁻¹ : ℂ) := by
  show twoPow (ofAdd 1)⁻¹ 1 = 2⁻¹
  rw [twoPow_apply]; simp

/-- Agreement: transport is Mathlib's `ObjectProperty.lift` of the restriction along `α⁻¹`.
Catalogue: nt-def-transport-of-representations-along-an-isomorphism-of-l-group. -/
theorem transport_eq_lift {M N : Type*} [Group M] [TopologicalSpace M] [Group N]
    [TopologicalSpace N] (α : M ≃ₜ* N) :
    SmoothRep.transport α = ObjectProperty.lift _
      (ObjectProperty.ι _ ⋙ Rep.resFunctor α.symm.toMulEquiv.toMonoidHom)
      (fun X => ((SmoothRep.transport α).obj X).property) := rfl

section Inner

variable {M N : Type*} [Group M] [TopologicalSpace M] [Group N] [TopologicalSpace N]

/-- The component at `X` of `α ≅ α ∘ η` for `η = (x ↦ m x m⁻¹)`: the intertwiner `X.ρ(m⁻¹)`, from
`n ↦ ρ(α⁻¹ n)` to `n ↦ ρ(m⁻¹ α⁻¹(n) m)`, with inverse `X.ρ(m)`. -/
def transportInnerIsoApp (α : M ≃ₜ* N) (m : M) (η : M ≃ₜ* M) (hη : ∀ x, η x = m * x * m⁻¹)
    (X : SmoothRep M) :
    (SmoothRep.transport α).obj X ≅ (SmoothRep.transport (η.trans α)).obj X :=
  ObjectProperty.isoMk _
    { hom := Rep.ofHom
        { toLinearMap := X.obj.ρ m⁻¹
          isIntertwining' := fun n => LinearMap.ext fun v => by
            show X.obj.ρ m⁻¹ (X.obj.ρ (α.symm n) v) = X.obj.ρ (η.symm (α.symm n)) (X.obj.ρ m⁻¹ v)
            have h : η.symm (α.symm n) = m⁻¹ * α.symm n * m := by
              apply η.injective; rw [η.apply_symm_apply, hη]; group
            rw [h, ← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
            congr 2; group }
      inv := Rep.ofHom
        { toLinearMap := X.obj.ρ m
          isIntertwining' := fun n => LinearMap.ext fun v => by
            show X.obj.ρ m (X.obj.ρ (η.symm (α.symm n)) v) = X.obj.ρ (α.symm n) (X.obj.ρ m v)
            have h : η.symm (α.symm n) = m⁻¹ * α.symm n * m := by
              apply η.injective; rw [η.apply_symm_apply, hη]; group
            rw [h, ← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
            congr 2; group }
      hom_inv_id := Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun v => by
        have key (w : X.obj.V) : X.obj.ρ m (X.obj.ρ m⁻¹ w) = w := by
          rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
        exact key v
      inv_hom_id := Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun v => by
        have key (w : X.obj.V) : X.obj.ρ m⁻¹ (X.obj.ρ m w) = w := by
          rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
        exact key v }

/-- Characterisation (BZ 1.7): if `η` is the inner automorphism `x ↦ m * x * m⁻¹` of `M`,
then transport along `α` and transport along `η.trans α` are isomorphic, by the
natural isomorphism whose component at `X` is `X.ρ(m⁻¹)`.
Catalogue: nt-def-transport-of-representations-along-an-isomorphism-of-l-group. -/
theorem transport_iso_of_inner (α : M ≃ₜ* N) (m : M) (η : M ≃ₜ* M)
    (hη : ∀ x, η x = m * x * m⁻¹) :
    ∃ e : SmoothRep.transport α ≅ SmoothRep.transport (η.trans α),
      ∀ (X : SmoothRep M) (v : X.obj.V), (e.hom.app X).hom.hom v = X.obj.ρ m⁻¹ v :=
  ⟨NatIso.ofComponents (transportInnerIsoApp α m η hη) fun {X Y} f =>
    ObjectProperty.hom_ext _ <| Rep.hom_ext <| Representation.IntertwiningMap.ext <|
      LinearMap.ext fun v => by
        show Y.obj.ρ m⁻¹ (f.hom.hom v) = f.hom.hom (X.obj.ρ m⁻¹ v)
        exact (Rep.hom_comm_apply f.hom m⁻¹ v).symm,
    fun _ _ => rfl⟩

end Inner

end LGroupBasicSanity

