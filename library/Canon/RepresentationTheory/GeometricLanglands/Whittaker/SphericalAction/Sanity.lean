import Canon.RepresentationTheory.GeometricLanglands.Whittaker.SphericalAction
import Canon.CategoryTheory.Monoidal.Action.Balanced
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

universe u v

open CategoryTheory MonoidalCategory
open MonoidalCategory.MonoidalLeftAction MonoidalCategory.MonoidalRightAction
open MonoidalOpposite

namespace CategoryTheory

namespace SphericalActionSanity

/-- Every `Op^{≤n}` is the closed subscheme `V(2) = Spec 𝔽₂` of `Spec ℤ`. -/
def twoOpers : ℕ+ → Ideal ℤ := fun _ => Ideal.span {2}

/-- `Discrete (ℤ/3)` (written multiplicatively), a monoidal category. -/
abbrev Z3 : Type := Discrete (Multiplicative (ZMod 3))

/-- The generator `1 ∈ ℤ/3`. -/
abbrev g3 : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1

/-- Inversion on `Z3`, anti-monoidal: `Z3 ⥤ Z3ᴹᵒᵖ`, `s ↦ s⁻¹`. -/
abbrev invZ3 : Z3 ⥤ Z3ᴹᵒᵖ := Discrete.monoidalFunctor invMonoidHom ⋙ mopFunctor Z3

/-- The pairing `⟨m, n⟩ = m⁻¹ n` on `Z3`. -/
def pairZ3 : Z3 ⥤ Z3 ⥤ Z3 := Discrete.functor fun m => Discrete.functor fun n => (⟨m⁻¹ * n⟩ : Z3)

/-- `n ↦ ⟨-, n⟩ = (m ↦ m⁻¹ n)` is fully faithful: `⟨1, n⟩ = n` recovers `n`. -/
def pairZ3FullyFaithful : pairZ3.flip.FullyFaithful where
  preimage {N N'} τ := Discrete.eqToHom (by
    have h := Discrete.eq_of_hom (τ.app ⟨1⟩)
    change (1 : Multiplicative (ZMod 3))⁻¹ * N.as = 1⁻¹ * N'.as at h
    simpa using h)
  map_preimage _ := by ext; exact Subsingleton.elim _ _
  preimage_map _ := Subsingleton.elim _ _

/-- The constant pairing `⟨M, N⟩ = pt` on `Type`. -/
def pointPairing : Type ⥤ Type ⥤ Discrete PUnit :=
  (Functor.const Type).obj ((Functor.const Type).obj ⟨PUnit.unit⟩)

/-- The identity of `Z3` is `Z3`-linear for the left self-action. -/
@[instance_reducible]
def idLeftLinearZ3 : (𝟭 Z3).LeftLinear Z3 where
  μₗ _ _ := 𝟙 _
  μₗ_naturality_left := by intros; exact Subsingleton.elim _ _
  μₗ_naturality_right := by intros; exact Subsingleton.elim _ _
  μₗ_associativity := by intros; exact Subsingleton.elim _ _
  μₗ_unitality := by intros; exact Subsingleton.elim _ _
  δₗ _ _ := 𝟙 _
  δₗ_naturality_left := by intros; exact Subsingleton.elim _ _
  δₗ_naturality_right := by intros; exact Subsingleton.elim _ _
  δₗ_associativity := by intros; exact Subsingleton.elim _ _
  δₗ_unitality_inv := by intros; exact Subsingleton.elim _ _
  μₗ_comp_δₗ := by intros; exact Subsingleton.elim _ _
  δₗ_comp_μₗ := by intros; exact Subsingleton.elim _ _

/-- The identity of a category with a right `C`-action is `C`-linear. -/
@[instance_reducible]
def idRightLinear (C : Type*) [Category C] [MonoidalCategory C] (D : Type*) [Category D]
    [MonoidalRightAction C D] : (𝟭 D).RightLinear C where
  μᵣ _ _ := 𝟙 _
  δᵣ _ _ := 𝟙 _
  μᵣ_comp_δᵣ _ _ := Category.id_comp _
  δᵣ_comp_μᵣ _ _ := Category.id_comp _

/-- The negative `-e` of a natural isomorphism of trifunctors into a preadditive category. -/
def negIso₃ {A B C V : Type*} [Category A] [Category B] [Category C] [Category V]
    [Preadditive V] {F G : A ⥤ B ⥤ C ⥤ V} (e : F ≅ G) : F ≅ G :=
  NatIso.ofComponents (fun a => NatIso.ofComponents (fun b => NatIso.ofComponents (fun c =>
    { hom := -((e.hom.app a).app b).app c
      inv := -((e.inv.app a).app b).app c
      hom_inv_id := by
        rw [Preadditive.neg_comp_neg, ← NatTrans.comp_app, ← NatTrans.comp_app,
          ← NatTrans.comp_app, e.hom_inv_id]; rfl
      inv_hom_id := by
        rw [Preadditive.neg_comp_neg, ← NatTrans.comp_app, ← NatTrans.comp_app,
          ← NatTrans.comp_app, e.inv_hom_id]; rfl })
    (fun f => by
      simp only [Preadditive.comp_neg, Preadditive.neg_comp, NatTrans.naturality]))
    (fun g => by
      ext c
      simp only [NatTrans.comp_app, NatIso.ofComponents_hom_app, Preadditive.comp_neg,
        Preadditive.neg_comp]
      exact congrArg Neg.neg (congr_app ((e.hom.app a).naturality g) c)))
    (fun f => by
      ext b c
      simp only [NatTrans.comp_app, NatIso.ofComponents_hom_app, Preadditive.comp_neg,
        Preadditive.neg_comp]
      rw [neg_inj]
      simpa only [NatTrans.comp_app] using congr_app (congr_app (e.hom.naturality f) b) c)

/-- The associator, a balancing of `⊗` for `C` acting on itself on both sides. -/
def assocBal (C : Type*) [Category C] [MonoidalCategory C] :
    bifunctorComp₁₂ (MonoidalRightAction.curriedAction C C).flip (curriedTensor C) ≅
      bifunctorComp₂₃ (curriedTensor C) (MonoidalLeftAction.curriedAction C C) :=
  NatIso.ofComponents (fun M => NatIso.ofComponents (fun S =>
    NatIso.ofComponents (fun N => α_ M S N) (fun f => associator_naturality_right M S f))
      (fun f => by ext N; exact associator_naturality_middle M f N))
    (fun f => by ext S N; exact associator_naturality_left f S N)

section Braided

variable (C : Type*) [Category C] [MonoidalCategory C] [BraidedCategory C]

theorem pairing_nat_right (M S : C) {X Y : C} (f : X ⟶ Y) :
    M ◁ S ◁ f ≫ (α_ M S Y).inv ≫ (β_ S M).inv ▷ Y =
      ((α_ M S X).inv ≫ (β_ S M).inv ▷ X) ≫ (S ⊗ M) ◁ f := by
  rw [associator_inv_naturality_right_assoc, whisker_exchange, Category.assoc]

theorem pairing_nat_middle (M : C) {S S' : C} (g : S ⟶ S') (N : C) :
    M ◁ g ▷ N ≫ (α_ M S' N).inv ≫ (β_ S' M).inv ▷ N =
      ((α_ M S N).inv ≫ (β_ S M).inv ▷ N) ≫ (g ▷ M) ▷ N := by
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight,
    BraidedCategory.braiding_inv_naturality_right, comp_whiskerRight, Category.assoc]

theorem pairing_nat_left {M M' : C} (h : M ⟶ M') (S N : C) :
    h ▷ (S ⊗ N) ≫ (α_ M' S N).inv ≫ (β_ S M').inv ▷ N =
      ((α_ M S N).inv ≫ (β_ S M).inv ▷ N) ≫ (S ◁ h) ▷ N := by
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight,
    BraidedCategory.braiding_inv_naturality_left, comp_whiskerRight, Category.assoc]

/-- `⟨M, S ⊗ N⟩ ≅ ⟨S ⊗ M, N⟩` for `⟨M, N⟩ = M ⊗ N` in a braided `C`, by `α⁻¹` and `β_{S,M}⁻¹`
(coherent for `σ = mopFunctor C`, anti-monoidal by the braiding). -/
def tensorPairingIso :
    bifunctorComp₂₃ (curriedTensor C) (MonoidalLeftAction.curriedAction C C) ≅
      bifunctorComp₁₂ (mopFunctor C ⋙ unmopFunctor C ⋙
        MonoidalLeftAction.curriedAction C C).flip (curriedTensor C) :=
  NatIso.ofComponents (fun M => NatIso.ofComponents (fun S =>
    NatIso.ofComponents (fun N => (α_ M S N).symm ≪≫ whiskerRightIso (β_ S M).symm N)
      (fun f => pairing_nat_right C M S f))
      (fun g => by ext N; exact pairing_nat_middle C M g N))
    (fun h => by ext S N; exact pairing_nat_left C h S N)

/-- The unit coherence of `tensorPairingIso`: `α⁻¹ ≫ β_{𝟙,M}⁻¹ ▷ N = M ◁ λ_N ≫ λ_M⁻¹ ▷ N`. -/
theorem tensorPairing_unit (M N : C) :
    (α_ M (𝟙_ C) N).inv ≫ (β_ (𝟙_ C) M).inv ▷ N = M ◁ (λ_ N).hom ≫ (λ_ M).inv ▷ N := by
  rw [← cancel_epi (α_ M (𝟙_ C) N).hom, Iso.hom_inv_id_assoc, triangle_assoc]
  rw [← comp_whiskerRight]
  congr 2
  rw [Iso.eq_comp_inv, Iso.inv_comp_eq, braiding_rightUnitor]

end Braided

/-- An isomorphism `f` in `ModuleCat ℚ` out of an object isomorphic to `ℚ` is not `-f`. -/
theorem hom_ne_neg {X Y : ModuleCat.{0} ℚ} (e : X ≅ ModuleCat.of ℚ ℚ) (f : X ≅ Y) :
    f.hom ≠ -f.hom := by
  intro h
  have h1 : 𝟙 X = -𝟙 X := by
    calc 𝟙 X = f.hom ≫ f.inv := f.hom_inv_id.symm
      _ = (-f.hom) ≫ f.inv := by rw [← h]
      _ = -𝟙 X := by rw [Preadditive.neg_comp, f.hom_inv_id]
  have h2 : 𝟙 (ModuleCat.of ℚ ℚ) = -𝟙 (ModuleCat.of ℚ ℚ) := by
    calc 𝟙 (ModuleCat.of ℚ ℚ) = e.inv ≫ 𝟙 X ≫ e.hom := by simp
      _ = -𝟙 (ModuleCat.of ℚ ℚ) := by
        rw [h1, Preadditive.neg_comp, Preadditive.comp_neg, Category.id_comp, e.inv_hom_id]
  have h3 := congrArg (fun g => g.hom (1 : ℚ)) h2
  simp only [ModuleCat.hom_neg, ModuleCat.hom_id, LinearMap.neg_apply, LinearMap.id_apply] at h3
  norm_num at h3

/-- The trivial monoidal category `Discrete PUnit` acts trivially on the right of any category. -/
@[instance_reducible]
def trivialRightAction (D : Type*) [Category D] :
    MonoidalRightAction (Discrete PUnit.{1}) D where
  actionObj d _ := d
  actionHomLeft f _ := f
  actionHomRight d _ _ _ := 𝟙 d
  actionAssocIso d _ _ := Iso.refl d
  actionUnitIso d := Iso.refl d

/-- The trivial monoidal category `Discrete PUnit` acts trivially on the left of any category. -/
@[instance_reducible]
def trivialLeftAction (D : Type*) [Category D] :
    MonoidalLeftAction (Discrete PUnit.{1}) D where
  actionObj _ d := d
  actionHomLeft _ d := 𝟙 d
  actionHomRight _ _ _ f := f
  actionAssocIso _ _ d := Iso.refl d
  actionUnitIso d := Iso.refl d

end SphericalActionSanity

open SphericalActionSanity

attribute [local instance] SphericalActionSanity.idRightLinear

/-- A zero object of `Whit(ĝ_crit–mod)` lies in every `Whit_{≤n}`: its support is empty.
Catalogue: rt-def-order-n-whittaker-subcategory-critical-level. -/
theorem whittakerOrderLE_of_subsingleton {W : Type*} [Category W] {A : Type u} [CommRing A]
    (Φ : W ≌ ModuleCat.{v} A) (opLe : ℕ+ → Ideal A) (n : ℕ+) (X : W)
    [Subsingleton (Φ.functor.obj X)] : whittakerOrderLE Φ opLe n X := by
  show Module.support A (Φ.functor.obj X) ⊆ _
  rw [Module.support_eq_empty]
  exact Set.empty_subset _

/-- `Whit_{≤n} ⊆ Whit_{≤m}` for `n ≤ m`, when `Op^{≤n} ⊆ Op^{≤m}`.
Catalogue: rt-def-order-n-whittaker-subcategory-critical-level. -/
theorem whittakerOrderLE_mono {W : Type*} [Category W] {A : Type u} [CommRing A]
    (Φ : W ≌ ModuleCat.{v} A) {opLe : ℕ+ → Ideal A} (hop : Antitone opLe) {n m : ℕ+}
    (hnm : n ≤ m) : whittakerOrderLE Φ opLe n ≤ whittakerOrderLE Φ opLe m :=
  fun _ hX => Set.Subset.trans hX
    (PrimeSpectrum.zeroLocus_anti_mono (SetLike.coe_subset_coe.mpr (hop hnm)))

/-- `ℤ/4`, which `2` does not kill, is set-theoretically supported on `V(2)`: it lies in
`Whit_{≤n}` for `Op^{≤n} = V(2)` (scheme-theoretic support would exclude it).
Catalogue: rt-def-order-n-whittaker-subcategory-critical-level. -/
theorem zmod4_mem_whittakerOrderLE (n : ℕ+) :
    whittakerOrderLE (Equivalence.refl : ModuleCat.{0} ℤ ≌ _) twoOpers n
      (ModuleCat.of ℤ (ZMod 4)) := by
  show Module.support ℤ (ZMod 4) ⊆ PrimeSpectrum.zeroLocus (Ideal.span {(2 : ℤ)} : Set ℤ)
  intro p hp
  have h4 : (4 : ℤ) ∈ p.asIdeal := Module.annihilator_le_of_mem_support hp
    (Module.mem_annihilator.mpr fun m => by
      simp only [zsmul_eq_mul, Int.cast_ofNat]
      rw [show (4 : ZMod 4) = 0 by decide, zero_mul])
  rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, Ideal.span_singleton_le_iff_mem]
  have h22 : (2 : ℤ) * 2 ∈ p.asIdeal := by norm_num; exact h4
  exact (p.isPrime.mem_or_mem h22).elim id id

/-- `ℤ`, supported on all of `Spec ℤ`, does not lie in `Whit_{≤n}` for `Op^{≤n} = V(2)`.
Catalogue: rt-def-order-n-whittaker-subcategory-critical-level. -/
theorem int_not_mem_whittakerOrderLE (n : ℕ+) :
    ¬ whittakerOrderLE (Equivalence.refl : ModuleCat.{0} ℤ ≌ _) twoOpers n
      (ModuleCat.of ℤ ℤ) := by
  intro h
  have h' : Module.support ℤ ℤ ⊆ PrimeSpectrum.zeroLocus (Ideal.span {(2 : ℤ)} : Set ℤ) := h
  have hbot : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℤ) ∈ Module.support ℤ ℤ :=
    Module.mem_support_iff'.mpr ⟨1, fun r hr => by simpa using hr⟩
  have h2 := h' hbot
  rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, Ideal.span_singleton_le_iff_mem] at h2
  exact two_ne_zero (Ideal.mem_bot.mp h2)

namespace FilteredWhittakerAveraging

variable {𝒞 : Type*} [Category 𝒞] {K : Type*} [Group K] {ι : Type*} [Preorder ι]
  (A : FilteredWhittakerAveraging 𝒞 K ι)

/-- `Av^α_{*,(N,χ)} X` is `(N^α, χ)`-equivariant.
Catalogue: rt-con-whittaker-averaging-functor-3. -/
theorem averaging_obj_equivariant (α : ι) (X : 𝒞) :
    A.equivariant (A.filtration α) ((A.averaging α).obj X) :=
  ((A.av α).obj X).property

/-- The `N^α` exhaust `L(N)_{ρ(ω_X),x}`.
Catalogue: rt-con-whittaker-averaging-functor-3. -/
theorem iSup_filtration : ⨆ α, A.filtration α = ⊤ :=
  eq_top_iff.mpr fun g _ => (A.exhaustive g).elim fun α hα => Subgroup.mem_iSup_of_mem α hα

/-- (9.10) for `N^α ⊆ N^α` is the identity of `Av^α_{*,(N,χ)}`.
Catalogue: rt-con-whittaker-averaging-functor-3. -/
theorem averagingComparison_refl (α : ι) : A.averagingComparison (le_refl α) = 𝟙 _ := by
  ext X
  exact ((A.equivariant _).ι.congr_map ((A.adj α).right_triangle_components X)).trans
    ((A.equivariant _).ι.map_id _)

/-- (9.10) followed by the counit `Av^α_{*,(N,χ)} → Id` is the counit of `Av^{α''}_{*,(N,χ)}`
(this characterises (9.10)).
Catalogue: rt-con-whittaker-averaging-functor-3. -/
theorem averagingComparison_comp_counit {α α'' : ι} (h : α ≤ α'') :
    A.averagingComparison h ≫ (A.adj α).counit = (A.adj α'').counit := by
  ext X
  have := (A.adj α).homEquiv_counit (g := (A.adj α).homEquiv
    ((ObjectProperty.ιOfLE (A.equivariant_anti (A.filtration_mono h))).obj ((A.av α'').obj X)) X
    ((A.adj α'').counit.app X))
  rw [Equiv.symm_apply_apply, Adjunction.homEquiv_unit] at this
  exact this.symm

end FilteredWhittakerAveraging

namespace MonoidalCategory.WhittakerCoefficient

/-- The tensor product of `Z3` is (E.38) for `Z3` acting on itself on both sides, with
`act = ⊗` balanced by the associator and identity projections.
Catalogue: rt-con-whittaker-coefficient-functors-sph-g-module-category-critica. -/
theorem nonempty_tensor :
    Nonempty (WhittakerCoefficient Z3 (curriedTensor Z3) (assocBal Z3) (𝟭 Z3) (𝟭 Z3)) :=
  ⟨{ actBal_assoc := fun _ _ _ _ => Subsingleton.elim _ _
     actBal_unit := fun _ _ => Subsingleton.elim _ _
     coeff := curriedTensor Z3
     balancing := Discrete.natIso fun M => Discrete.natIso fun S => Discrete.natIso fun N =>
       Discrete.eqToIso (mul_assoc M.as S.as N.as)
     balancing_assoc := fun _ _ _ _ => Subsingleton.elim _ _
     balancing_unit := fun _ _ => Subsingleton.elim _ _
     fac := Discrete.natIso fun _ => Discrete.natIso fun _ => Iso.refl _
     fac_balancing := fun _ _ _ => Subsingleton.elim _ _ }⟩

/-- Agreement with `BalancedFunctor` (qt-def-balanced-functor): for `k`-linear `Whit_*(G)`,
`Sph(𝒜)`, `Whit_*(𝒜)` and a `k`-linear `coeff`, (E.38) with its balancing is a `k`-linear
`Sph_G`-balanced functor, with the same underlying functor and the same balancing.
Catalogue: rt-con-whittaker-coefficient-functors-sph-g-module-category-critica. -/
theorem exists_balancedFunctor (k : Type*) [CommRing k] {𝒮 : Type*} [Category 𝒮]
    [MonoidalCategory 𝒮] {Gr SphA 𝒜 Ws WA : Type*} [Category Gr] [Category SphA] [Category 𝒜]
    [Category Ws] [Category WA] [Preadditive Ws] [Linear k Ws] [Preadditive SphA]
    [Linear k SphA] [Preadditive WA] [Linear k WA] [MonoidalRightAction 𝒮 Gr]
    [MonoidalLeftAction 𝒮 SphA] [MonoidalRightAction 𝒮 Ws] {act : Gr ⥤ SphA ⥤ 𝒜}
    {actBal : bifunctorComp₁₂ (MonoidalRightAction.curriedAction 𝒮 Gr).flip act ≅
      bifunctorComp₂₃ act (MonoidalLeftAction.curriedAction 𝒮 SphA)}
    {p : Gr ⥤ Ws} [p.RightLinear 𝒮] {pA : 𝒜 ⥤ WA}
    (W : WhittakerCoefficient 𝒮 act actBal p pA) [W.coeff.Additive] [W.coeff.Linear k]
    [∀ M, (W.coeff.obj M).Additive] [∀ M, (W.coeff.obj M).Linear k] :
    ∃ B : BalancedFunctor k 𝒮 Ws SphA WA, ∃ _ : B.functor = W.coeff,
      ∀ M S N, HEq (B.balancing M S N) (((W.balancing.app M).app S).app N) :=
  ⟨{ functor := W.coeff
     balancing := fun M S N => ((W.balancing.app M).app S).app N
     naturality_left := fun f S N => by
       exact congr_app (congr_app (W.balancing.hom.naturality f) S) N
     naturality_mid := fun M _ _ g N => by
       exact congr_app ((W.balancing.hom.app M).naturality g) N
     naturality_right := fun M S _ _ h => by
       exact ((W.balancing.hom.app M).app S).naturality h
     balancing_assoc := fun M S T N => by
       refine (Iso.eq_comp_inv ((W.coeff.obj M).mapIso (αₗ S T N))).mp ?_
       exact (W.balancing_assoc M S T N).trans (by simp only [Category.assoc]; rfl)
     balancing_unit := fun M N => by
       exact (Iso.eq_comp_inv ((W.coeff.obj M).mapIso (λₗ[𝒮] N))).mp (W.balancing_unit M N) },
    rfl, fun _ _ _ => HEq.rfl⟩

/-- No (E.38) for these data ignores its first argument: `coeff(M, N) = N` is not balanced.
Catalogue: rt-con-whittaker-coefficient-functors-sph-g-module-category-critica. -/
theorem not_exists_coeff_snd :
    ¬ ∃ W : WhittakerCoefficient Z3 (curriedTensor Z3) (assocBal Z3) (𝟭 Z3) (𝟭 Z3),
      ∀ M N : Z3, (W.coeff.obj M).obj N = N := by
  rintro ⟨W, hW⟩
  have h := Discrete.eq_of_hom (((W.balancing.hom.app ⟨1⟩).app ⟨g3⟩).app ⟨1⟩)
  change ((W.coeff.obj ((Discrete.mk 1 : Z3) ⊙ᵣ (Discrete.mk g3 : Z3))).obj
    (Discrete.mk 1)).as = ((W.coeff.obj (Discrete.mk 1)).obj
      ((Discrete.mk g3 : Z3) ⊙ₗ (Discrete.mk 1 : Z3))).as at h
  rw [hW, hW] at h
  change (1 : Multiplicative (ZMod 3)) = g3 * 1 at h
  exact absurd h (by decide)

/-- The negated associator `-α` is a natural isomorphism `act(M ⊗ S, N) ≅ act(M, S ⊗ N)` for
`act = ⊗` on `ModuleCat ℚ`, but not a coherent balancing: no (E.38) is induced by `act` with it
(`-α_{M,𝟙,N} ≠ ρ_M ▷ N ≫ M ◁ λ_N⁻¹ = α_{M,𝟙,N}` on `M = N = ℚ`).
Catalogue: rt-con-whittaker-coefficient-functors-sph-g-module-category-critica. -/
theorem isEmpty_negAssocBal :
    IsEmpty (WhittakerCoefficient (ModuleCat.{0} ℚ) (curriedTensor (ModuleCat.{0} ℚ))
      (negIso₃ (assocBal (ModuleCat.{0} ℚ))) (𝟭 _) (𝟭 _)) := by
  refine ⟨fun W => ?_⟩
  have h := W.actBal_unit (𝟙_ _) (𝟙_ _)
  have e : -(α_ (𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ _) (𝟙_ _)).hom =
      (α_ (𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ _) (𝟙_ _)).hom := by
    refine Eq.trans rfl (h.trans ?_)
    change (ρ_ _).hom ▷ _ ≫ _ ◁ (λ_ _).inv = _
    rw [← triangle, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
  have h' := neg_eq_iff_eq_neg.mp e
  exact hom_ne_neg (α_ _ _ _ ≪≫ λ_ _ ≪≫ λ_ _) (α_ _ _ _) h'

/-- The balancing of (E.38) is determined by `act`: with `p = 𝟭` (identity `μᵣ`), it is the
balancing of `act`, whiskered by `pA`, transported along `fac`.
Catalogue: rt-con-whittaker-coefficient-functors-sph-g-module-category-critica. -/
theorem balancing_eq_of_id {𝒮 : Type*} [Category 𝒮] [MonoidalCategory 𝒮]
    {Gr SphA 𝒜 WA : Type*} [Category Gr] [Category SphA] [Category 𝒜] [Category WA]
    [MonoidalRightAction 𝒮 Gr] [MonoidalLeftAction 𝒮 SphA] {act : Gr ⥤ SphA ⥤ 𝒜}
    {actBal : bifunctorComp₁₂ (MonoidalRightAction.curriedAction 𝒮 Gr).flip act ≅
      bifunctorComp₂₃ act (MonoidalLeftAction.curriedAction 𝒮 SphA)} {pA : 𝒜 ⥤ WA}
    (W : WhittakerCoefficient 𝒮 act actBal (𝟭 Gr) pA) (M : Gr) (S : 𝒮) (N : SphA) :
    ((W.balancing.hom.app M).app S).app N =
      (W.fac.hom.app (M ⊙ᵣ S)).app N ≫ pA.map (((actBal.hom.app M).app S).app N) ≫
        (W.fac.inv.app M).app (S ⊙ₗ N) := by
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine (Iso.eq_comp_inv ((W.fac.app M).app (S ⊙ₗ N))).mpr ?_
  refine (W.fac_balancing M S N).trans ?_
  change (W.coeff.map (𝟙 (M ⊙ᵣ S))).app N ≫ _ = _
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  rfl

section Trivial

attribute [local instance] trivialRightAction trivialLeftAction

/-- Degenerate case: for the trivial monoidal category `Discrete PUnit` acting trivially, the
balancing of (E.38) is the identity, and (E.38) reduces to `coeff` with `fac`.
Catalogue: rt-con-whittaker-coefficient-functors-sph-g-module-category-critica. -/
theorem balancing_eq_id_of_discretePUnit {Gr SphA 𝒜 Ws WA : Type*} [Category Gr]
    [Category SphA] [Category 𝒜] [Category Ws] [Category WA] {act : Gr ⥤ SphA ⥤ 𝒜}
    {actBal : bifunctorComp₁₂ (MonoidalRightAction.curriedAction (Discrete PUnit.{1}) Gr).flip
      act ≅ bifunctorComp₂₃ act (MonoidalLeftAction.curriedAction (Discrete PUnit.{1}) SphA)}
    {p : Gr ⥤ Ws} [p.RightLinear (Discrete PUnit.{1})] {pA : 𝒜 ⥤ WA}
    (W : WhittakerCoefficient (Discrete PUnit.{1}) act actBal p pA) (M : Ws)
    (S : Discrete PUnit.{1}) (N : SphA) : ((W.balancing.hom.app M).app S).app N = 𝟙 _ := by
  obtain ⟨⟨⟩⟩ := S
  refine (W.balancing_unit M N).trans ?_
  change (W.coeff.map (𝟙 M)).app N ≫ (W.coeff.obj M).map (𝟙 N) = _
  simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id]
  rfl

end Trivial

variable {𝒮 : Type*} [Category 𝒮] [MonoidalCategory 𝒮] {Gr SphA 𝒜 Ws WA : Type*} [Category Gr]
  [Category SphA] [Category 𝒜] [Category Ws] [Category WA] [MonoidalRightAction 𝒮 Gr]
  [MonoidalLeftAction 𝒮 SphA] [MonoidalRightAction 𝒮 Ws] {act : Gr ⥤ SphA ⥤ 𝒜}
  {actBal : bifunctorComp₁₂ (MonoidalRightAction.curriedAction 𝒮 Gr).flip act ≅
    bifunctorComp₂₃ act (MonoidalLeftAction.curriedAction 𝒮 SphA)}

/-- (E.39) is compatible with the `Sph_G`-actions: `(E.39)(S ⋆ N)(M) ≅ (E.39)(N)(M ⋆ S)`.
Catalogue: rt-con-whittaker-coefficient-functors-sph-g-module-category-critica. -/
theorem coeffDual_action {p : Gr ⥤ Ws} [p.RightLinear 𝒮] {pA : 𝒜 ⥤ WA}
    (W : WhittakerCoefficient 𝒮 act actBal p pA) (S : 𝒮) (N : SphA) (M : Ws) :
    Nonempty ((W.coeffDual.obj (S ⊙ₗ N)).obj M ≅ (W.coeffDual.obj N).obj (M ⊙ᵣ S)) :=
  ⟨(((W.balancing.app M).app S).app N).symm⟩

/-- With identity projections `Whit_*(G) = D-mod_crit(Gr)`, `Whit_*(𝒜) = 𝒜`, (E.38) is `act`.
Catalogue: rt-con-whittaker-coefficient-functors-sph-g-module-category-critica. -/
theorem coeff_obj_iso_act (W : WhittakerCoefficient 𝒮 act actBal (𝟭 Gr) (𝟭 𝒜)) (M : Gr)
    (N : SphA) : Nonempty ((W.coeff.obj M).obj N ≅ (act.obj M).obj N) :=
  ⟨(W.fac.app M).app N⟩

end MonoidalCategory.WhittakerCoefficient

namespace MonoidalCategory.SphericalWhittakerAction

/-- With the involution `σ = (-)⁻¹` (anti-monoidal), the pairing `⟨m, n⟩ = m⁻¹ n` on `Z3` is
compatible with the self-actions: `⟨m, s n⟩ = ⟨s⁻¹ m, n⟩`.
Catalogue: rt-con-sphg-acts-whittaker-categories-compatibly-duality. -/
theorem nonempty_inv : Nonempty (SphericalWhittakerAction Z3 invZ3 pairZ3 (𝟭 Z3)) :=
  ⟨{ pairingIso := Discrete.natIso fun M => Discrete.natIso fun S => Discrete.natIso fun N =>
        Discrete.eqToIso (by
          show M.as⁻¹ * (S.as * N.as) = (S.as⁻¹ * M.as)⁻¹ * N.as
          simp only [mul_inv_rev, inv_inv, mul_assoc])
     pairingIso_assoc := fun _ _ _ _ => Subsingleton.elim _ _
     pairingIso_unit := fun _ _ => Subsingleton.elim _ _
     pairing_fullyFaithful := pairZ3FullyFaithful
     thetaLinear := idLeftLinearZ3 }⟩

/-- Without the involution (`σ = 𝟭`, anti-monoidal by the braiding) the same pairing is not
compatible: `⟨1, g⟩ ≠ ⟨g, 1⟩`.
Catalogue: rt-con-sphg-acts-whittaker-categories-compatibly-duality. -/
theorem isEmpty_id : IsEmpty (SphericalWhittakerAction Z3 (mopFunctor Z3) pairZ3 (𝟭 Z3)) := by
  refine ⟨fun W => ?_⟩
  have h := Discrete.eq_of_hom (((W.pairingIso.hom.app ⟨1⟩).app ⟨g3⟩).app ⟨1⟩)
  change (1 : Multiplicative (ZMod 3))⁻¹ * (g3 * 1) = (g3 * 1)⁻¹ * 1 at h
  exact absurd h (by decide)

/-- Degenerate pairing: the constant pairing to a point, for `Type` acting on itself, is not
compatible with duality for any `σ` and `Θ`: `N ↦ ⟨-, N⟩` identifies the distinct maps
`id, not : Bool → Bool`, so it is not faithful.
Catalogue: rt-con-sphg-acts-whittaker-categories-compatibly-duality. -/
theorem isEmpty_pointPairing (σ : Type ⥤ Typeᴹᵒᵖ) [σ.Monoidal] (theta : Type ⥤ Type) :
    IsEmpty (SphericalWhittakerAction Type σ pointPairing theta) := by
  refine ⟨fun W => ?_⟩
  have h := W.pairing_fullyFaithful.map_injective (f := TypeCat.ofHom (id : Bool → Bool))
    (g := TypeCat.ofHom not) (by ext; exact Subsingleton.elim _ _)
  exact absurd (congrArg (fun f => f true) h) (by decide)

/-- For `C` acting on itself with `⟨M, N⟩ = M ⊗ N` and `σ = 𝟭` (anti-monoidal by the braiding),
the unit coherence pins `pairingIso` at `S = 𝟙` to `α⁻¹ ≫ β_{𝟙,M}⁻¹ ▷ N`.
Catalogue: rt-con-sphg-acts-whittaker-categories-compatibly-duality. -/
theorem tensor_pairingIso_unit {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    {theta : C ⥤ C} (D : SphericalWhittakerAction C (mopFunctor C) (curriedTensor C) theta)
    (M N : C) :
    ((D.pairingIso.hom.app M).app (𝟙_ C)).app N = (α_ M (𝟙_ C) N).inv ≫ (β_ (𝟙_ C) M).inv ▷ N := by
  refine (D.pairingIso_unit M N).trans ?_
  rw [tensorPairing_unit]
  change M ◁ (λ_ N).hom ≫ ((λ_ M).inv ≫ 𝟙 (𝟙_ C) ⊵ₗ M) ▷ N = _
  rw [MonoidalLeftAction.id_actionHomLeft]
  exact congrArg (M ◁ (λ_ N).hom ≫ ·) (congrArg (· ▷ N) (Category.comp_id (λ_ M).inv))

/-- An incoherent `pairingIso` is rejected: for `ModuleCat ℚ` acting on itself, `⟨M, N⟩ = M ⊗ N`
and `σ = 𝟭` (anti-monoidal by the braiding), the negative of the associator-and-braiding
isomorphism `⟨M, S ⊗ N⟩ ≅ ⟨S ⊗ M, N⟩` is natural but violates the unit coherence on `M = N = ℚ`.
Catalogue: rt-con-sphg-acts-whittaker-categories-compatibly-duality. -/
theorem not_exists_negPairingIso :
    ¬ ∃ D : SphericalWhittakerAction (ModuleCat.{0} ℚ) (mopFunctor _)
        (curriedTensor (ModuleCat.{0} ℚ)) (𝟭 _),
      D.pairingIso = negIso₃ (tensorPairingIso (ModuleCat.{0} ℚ)) := by
  rintro ⟨D, hD⟩
  have h := tensor_pairingIso_unit D (𝟙_ _) (𝟙_ _)
  rw [hD] at h
  let x : (𝟙_ (ModuleCat.{0} ℚ)) ⊗ (𝟙_ _) ⊗ (𝟙_ _) ≅ ((𝟙_ _) ⊗ (𝟙_ _)) ⊗ (𝟙_ _) :=
    (α_ _ _ _).symm ≪≫ whiskerRightIso (β_ _ _).symm _
  have h' : -x.hom = x.hom := h
  exact hom_ne_neg (λ_ _ ≪≫ λ_ _) x (neg_eq_iff_eq_neg.mp h')

end MonoidalCategory.SphericalWhittakerAction

end CategoryTheory
