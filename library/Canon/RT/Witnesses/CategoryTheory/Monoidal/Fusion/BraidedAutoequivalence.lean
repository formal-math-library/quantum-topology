import Canon.CategoryTheory.Monoidal.Fusion.BraidedAutoequivalence
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.RepresentationTheory.FDRep
import Mathlib.RepresentationTheory.FinGroupCharZero
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

noncomputable section

universe u

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory

namespace RT.Witnesses.CategoryTheory.Monoidal.Fusion.BraidedAutoequivalence

open Limits Module

attribute [local instance] Abelian.hasFiniteBiproducts

section Vec

variable {k : Type u} [Field k]

/-- `Hom(𝟙, W) ≃ W` in `Vec`, `f ↦ f 1`. -/
def homUnitEquiv (W : FGModuleCat.{u} k) : (𝟙_ (FGModuleCat.{u} k) ⟶ W) ≃ₗ[k] W where
  toFun f := f.hom.hom 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := FGModuleCat.ofHom (LinearMap.toSpanSingleton k W w)
  left_inv _ := FGModuleCat.hom_ext (LinearMap.ext_ring (one_smul k _))
  right_inv w := one_smul k w

/-- A monomorphism of `Vec` is injective. -/
theorem injective_of_mono {X Y : FGModuleCat.{u} k} (f : Y ⟶ X) [Mono f] :
    Function.Injective f.hom.hom := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro y hy
  let ι : FGModuleCat.of k (LinearMap.ker f.hom.hom) ⟶ Y :=
    FGModuleCat.ofHom (LinearMap.ker f.hom.hom).subtype
  have h : ι ≫ f = 0 ≫ f := by
    ext z
    simp only [ι, Limits.zero_comp]
    exact z.2
  exact congrArg (fun g => g.hom.hom ⟨y, hy⟩) ((cancel_mono f).1 h)

end Vec

section Rep

/-- `(⨁ S) ⊞ (⨁ T) ≅ ⨁ (S ⊔ T)`. -/
def biprodBiproductSumIso {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C]
    [HasBinaryBiproducts C] {ι κ : Type} [Finite ι] [Finite κ] (S : ι → C) (T : κ → C) :
    (⨁ S) ⊞ (⨁ T) ≅ ⨁ Sum.elim S T where
  hom := biprod.desc (biproduct.desc (f := S) fun i => biproduct.ι (Sum.elim S T) (Sum.inl i))
    (biproduct.desc (f := T) fun j => biproduct.ι (Sum.elim S T) (Sum.inr j))
  inv := biproduct.desc fun
    | .inl i => biproduct.ι S i ≫ biprod.inl
    | .inr j => biproduct.ι T j ≫ biprod.inr
  hom_inv_id := by
    apply biprod.hom_ext' <;> refine biproduct.hom_ext' _ _ fun i => ?_ <;>
      simp only [biprod.inl_desc_assoc, biprod.inr_desc_assoc, Category.comp_id] <;>
      erw [biproduct.ι_desc_assoc, biproduct.ι_desc] <;> rfl
  inv_hom_id := by
    refine biproduct.hom_ext' _ _ fun i => ?_
    rcases i with i | i <;> erw [biproduct.ι_desc_assoc, Category.comp_id]
    · change (biproduct.ι S i ≫ biprod.inl) ≫ _ = _
      rw [Category.assoc, biprod.inl_desc]
      exact biproduct.ι_desc _ _
    · change (biproduct.ι T i ≫ biprod.inr) ≫ _ = _
      rw [Category.assoc, biprod.inr_desc]
      exact biproduct.ι_desc _ _

variable {G : Type} [Group G]

/-- `Rep_ℚ(G)` is rigid: right duals, and left duals through the braiding. -/
instance fdRepRigid : RigidCategory (FDRep ℚ G) :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

/-- Isomorphic representations have the same dimension. -/
theorem fdRep_finrank_eq_of_iso {X Y : FDRep ℚ G} (e : X ≅ Y) :
    finrank ℚ X = finrank ℚ Y :=
  (FDRep.isoToLinearEquiv e).finrank_eq

/-- `dim (Y ⊞ Z) = dim Y + dim Z` in `Rep_ℚ(G)`. -/
theorem fdRep_finrank_biprod (Y Z : FDRep ℚ G) :
    finrank ℚ (Y ⊞ Z : FDRep ℚ G) = finrank ℚ Y + finrank ℚ Z := by
  let F := forget₂ (FGModuleCat ℚ) (ModuleCat ℚ)
  have := preservesBinaryBiproducts_of_preservesBiproducts (Action.forget (FGModuleCat ℚ) G)
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  let e := F.mapIso ((Action.forget (FGModuleCat ℚ) G).mapBiprod Y Z) ≪≫ F.mapBiprod _ _ ≪≫
    ModuleCat.biprodIsoProd _ _
  have h : finrank ℚ (Y ⊞ Z : FDRep ℚ G) = finrank ℚ (Y × Z) := e.toLinearEquiv.finrank_eq
  rw [h, Module.finrank_prod]

/-- A representation of dimension `0` is a zero object. -/
theorem fdRep_isZero_of_finrank_eq_zero {X : FDRep ℚ G} (h : finrank ℚ X = 0) : IsZero X := by
  have : Subsingleton X := Module.finrank_zero_iff.1 h
  rw [IsZero.iff_id_eq_zero]
  ext x
  exact Subsingleton.elim _ _

/-- The source of a nonzero morphism has positive dimension. -/
theorem fdRep_finrank_pos_of_ne_zero {X Y : FDRep ℚ G} (f : Y ⟶ X) (hf : f ≠ 0) :
    0 < finrank ℚ Y := by
  refine Nat.pos_of_ne_zero fun h => hf ?_
  exact (fdRep_isZero_of_finrank_eq_zero h).eq_of_src _ _

/-- A monomorphism of `Rep_ℚ(G)` is injective. -/
theorem fdRep_injective_of_mono {X Y : FDRep ℚ G} (f : Y ⟶ X) [Mono f] :
    Function.Injective f.hom.hom.hom :=
  injective_of_mono ((Action.forget (FGModuleCat ℚ) G).map f)

/-- A monomorphism which is not an isomorphism lowers the dimension. -/
theorem fdRep_finrank_lt_of_mono {X Y : FDRep ℚ G} (f : Y ⟶ X) [Mono f] (hf : ¬ IsIso f) :
    finrank ℚ Y < finrank ℚ X := by
  have hi := fdRep_injective_of_mono f
  refine lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_injective hi) fun h => hf ?_
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).1 hi
  let e := LinearEquiv.ofBijective f.hom.hom.hom ⟨hi, hs⟩
  have : IsIso f.hom := e.toFGModuleCatIso.isIso_hom
  exact Action.isIso_hom_mk f.hom f.comm

/-- `End(𝟙) = ℚ` in `Rep_ℚ(G)`. -/
theorem fdRep_finrank_end_unit : finrank ℚ (𝟙_ (FDRep ℚ G) ⟶ 𝟙_ (FDRep ℚ G)) = 1 := by
  apply le_antisymm
  · refine (LinearMap.finrank_le_finrank_of_injective
      (f := (forget₂ (FDRep ℚ G) (FGModuleCat ℚ)).mapLinearMap ℚ)
      (Functor.map_injective (forget₂ (FDRep ℚ G) (FGModuleCat ℚ)))).trans ?_
    exact ((homUnitEquiv (k := ℚ) (𝟙_ _)).finrank_eq.trans (Module.finrank_self ℚ)).le
  · refine Module.finrank_pos_iff_exists_ne_zero.2 ⟨𝟙 _, fun h => ?_⟩
    exact one_ne_zero (α := ℚ) (congrArg (fun f => f.hom.hom.hom (1 : ℚ)) h)

variable [Finite G]

/-- The order of a finite group is invertible in `ℚ`. -/
instance neZero_card : NeZero (Nat.card G : ℚ) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩

/-- Helper (Maschke): every object of `Rep_ℚ(G)`, `G` finite, is a finite biproduct of simple
objects, by induction on the dimension (every monomorphism splits, all objects being
injective). -/
theorem fdRep_exists_iso_biproduct_simple (n : ℕ) : ∀ X : FDRep ℚ G, finrank ℚ X = n →
    ∃ (ι : Type) (_ : Fintype ι) (S : ι → FDRep ℚ G),
      (∀ i, Simple (S i)) ∧ Nonempty (X ≅ ⨁ S) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X hX
  by_cases hz : IsZero X
  · refine ⟨Empty, inferInstance, (Empty.elim : Empty → FDRep ℚ G), fun i => i.elim, ⟨hz.iso ?_⟩⟩
    rw [IsZero.iff_id_eq_zero]
    exact biproduct.hom_ext _ _ fun i => i.elim
  by_cases hs : Nonempty (Simple X)
  · exact ⟨Unit, inferInstance, fun _ => X, fun _ => hs.some,
      ⟨(biproductUniqueIso (fun _ : Unit => X)).symm⟩⟩
  obtain ⟨Y, f, _, hf⟩ : ∃ (Y : FDRep ℚ G) (f : Y ⟶ X) (_ : Mono f), ¬ (IsIso f ↔ f ≠ 0) := by
    by_contra! h
    exact hs ⟨⟨@fun Y f hm => h Y f hm⟩⟩
  have hf0 : f ≠ 0 ∧ ¬ IsIso f := by
    by_cases hi : IsIso f
    · refine absurd ?_ hz
      have h0 : f = 0 := by by_contra h; exact hf ⟨fun _ => h, fun _ => hi⟩
      subst h0
      rw [IsZero.iff_id_eq_zero, ← IsIso.inv_hom_id (0 : Y ⟶ X), Limits.comp_zero]
    · exact ⟨fun h => hf ⟨fun h' => absurd h' hi, fun h' => absurd h h'⟩, hi⟩
  have : IsSplitMono f := IsSplitMono.mk' ⟨Injective.factorThru (𝟙 Y) f,
    Injective.comp_factorThru _ _⟩
  let e : X ≅ Y ⊞ cokernel f :=
    biprod.uniqueUpToIso _ _ (isBilimitBinaryBiconeOfIsSplitMonoOfCokernel (cokernelIsCokernel f))
  have hsum := (fdRep_finrank_eq_of_iso e).trans (fdRep_finrank_biprod _ _)
  have hY := fdRep_finrank_lt_of_mono f hf0.2
  have hY0 := fdRep_finrank_pos_of_ne_zero f hf0.1
  obtain ⟨ι, _, S, hS, ⟨eY⟩⟩ := ih _ (hX ▸ hY) Y rfl
  have hZ : finrank ℚ (cokernel f).V < n := by omega
  obtain ⟨κ, _, T, hT, ⟨eZ⟩⟩ := ih _ hZ (cokernel f) rfl
  exact ⟨ι ⊕ κ, inferInstance, Sum.elim S T, fun | .inl i => hS i | .inr j => hT j,
    ⟨e ≪≫ biprod.mapIso eY eZ ≪≫ biprodBiproductSumIso S T⟩⟩

/-- The decomposition into simples, indexed by `Fin n`. -/
theorem fdRep_exists_iso_biproduct_simple_fin (X : FDRep ℚ G) :
    ∃ (n : ℕ) (S : Fin n → FDRep ℚ G), (∀ i, Simple (S i)) ∧ Nonempty (X ≅ ⨁ S) := by
  obtain ⟨ι, _, S, hS, ⟨e⟩⟩ := fdRep_exists_iso_biproduct_simple _ X rfl
  let eι := Fintype.equivFin ι
  exact ⟨Fintype.card ι, S ∘ eι.symm, fun i => hS _,
    ⟨e ≪≫ biproduct.whiskerEquiv eι fun i => eqToIso (congrArg S (eι.symm_apply_apply i))⟩⟩

end Rep

section RepZModTwo

open Multiplicative

/-- Every element of `ℤ/2` is `1` or the generator. -/
theorem zmodTwo_cases (a : Multiplicative (ZMod 2)) : a = 1 ∨ a = ofAdd 1 := by
  obtain ⟨b, rfl⟩ : ∃ b : ZMod 2, ofAdd b = a := ⟨toAdd a, rfl⟩
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The generator of `ℤ/2` is not the identity. -/
theorem zmodTwo_gen_ne_one : (ofAdd 1 : Multiplicative (ZMod 2)) ≠ 1 := by decide

/-- The generator of `ℤ/2` squares to the identity. -/
theorem zmodTwo_gen_mul_gen : (ofAdd 1 : Multiplicative (ZMod 2)) * ofAdd 1 = 1 := by decide

/-- The sign representation of `ℤ/2` on `ℚ`: the generator acts by `-1`. -/
def signRep : Representation ℚ (Multiplicative (ZMod 2)) ℚ where
  toFun a := if a = 1 then LinearMap.id else -LinearMap.id
  map_one' := if_pos rfl
  map_mul' a b := by
    rcases zmodTwo_cases a with rfl | rfl <;> rcases zmodTwo_cases b with rfl | rfl <;>
      ext <;> simp [zmodTwo_gen_mul_gen]

/-- The trivial representation `ℚ` of `ℤ/2`. -/
abbrev trivialRepZModTwo : FDRep ℚ (Multiplicative (ZMod 2)) :=
  FDRep.of (Representation.trivial ℚ (Multiplicative (ZMod 2)) ℚ)

/-- The sign representation `ℚ_-` of `ℤ/2`. -/
abbrev signRepZModTwo : FDRep ℚ (Multiplicative (ZMod 2)) := FDRep.of signRep

/-- The morphism `ℚ_χ → X`, `c ↦ c w`, for a vector `w` on which `ℤ/2` acts by `χ`. -/
def lineHom (χ : Representation ℚ (Multiplicative (ZMod 2)) ℚ)
    (X : FDRep ℚ (Multiplicative (ZMod 2))) (w : X) (hw : ∀ a c, X.ρ a (c • w) = χ a c • w) :
    FDRep.of χ ⟶ X where
  hom := FGModuleCat.ofHom (LinearMap.toSpanSingleton ℚ X w)
  comm a := FGModuleCat.hom_ext (LinearMap.ext fun c => (hw a c).symm)

/-- A line `ℚ_χ → X` through a nonzero vector of a simple `X` is an isomorphism. -/
theorem nonempty_iso_of_simple (χ : Representation ℚ (Multiplicative (ZMod 2)) ℚ)
    (X : FDRep ℚ (Multiplicative (ZMod 2))) [Simple X] (w : X) (h0 : w ≠ 0)
    (hw : ∀ a c, X.ρ a (c • w) = χ a c • w) : Nonempty (X ≅ FDRep.of χ) := by
  let f := lineHom χ X w hw
  have : Mono f := ⟨fun u v huv => by
    ext y
    exact smul_left_injective ℚ h0 (congrArg (fun t => t.hom.hom.hom y) huv)⟩
  have hf : f ≠ 0 := fun h =>
    h0 ((one_smul ℚ w).symm.trans (congrArg (fun t => t.hom.hom.hom (1 : ℚ)) h))
  have := (Simple.mono_isIso_iff_nonzero f).2 hf
  exact ⟨(asIso f).symm⟩

/-- Every simple object of `Rep_ℚ(ℤ/2)` is the trivial or the sign line. -/
theorem zmodTwo_iso_of_simple (X : FDRep ℚ (Multiplicative (ZMod 2))) [Simple X] :
    Nonempty (X ≅ trivialRepZModTwo) ∨ Nonempty (X ≅ signRepZModTwo) := by
  obtain ⟨x, hx⟩ : ∃ x : X, x ≠ 0 := by
    by_contra! h
    exact id_nonzero X (by ext x; exact h x)
  have hgg (v : X) : X.ρ (ofAdd 1) (X.ρ (ofAdd 1) v) = v := by
    rw [← Module.End.mul_apply, ← map_mul, zmodTwo_gen_mul_gen, map_one, Module.End.one_apply]
  by_cases hp : x + X.ρ (ofAdd 1) x = 0
  · right
    refine nonempty_iso_of_simple signRep X (x - X.ρ (ofAdd 1) x) (fun h => hx ?_) ?_
    · have h2 : (2 : ℚ) • x = (x + X.ρ (ofAdd 1) x) + (x - X.ρ (ofAdd 1) x) := by module
      rw [hp, h, add_zero] at h2
      exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
    · intro a c
      rcases zmodTwo_cases a with rfl | rfl
      · simp [signRep]
      · simp only [signRep, MonoidHom.coe_mk, OneHom.coe_mk, if_neg zmodTwo_gen_ne_one,
          LinearMap.neg_apply, LinearMap.id_apply, map_smul, map_sub, hgg, neg_smul]
        module
  · left
    refine nonempty_iso_of_simple _ X (x + X.ρ (ofAdd 1) x) hp ?_
    intro a c
    rcases zmodTwo_cases a with rfl | rfl
    · simp
    · simp only [Representation.trivial, MonoidHom.one_apply, Module.End.one_apply, map_smul,
        map_add, hgg]
      module

/-- `Rep_ℚ(ℤ/2)` is a fusion category, with simple objects the trivial and sign lines
(Maschke: every object is a finite biproduct of simples). -/
instance isFusionCategory_repZModTwo :
    IsFusionCategory ℚ (FDRep ℚ (Multiplicative (ZMod 2))) where
  finiteDimensional_hom _ _ := inferInstance
  exists_iso_biproduct_simple := fdRep_exists_iso_biproduct_simple_fin
  exists_simple_representatives := by
    refine ⟨2, ![trivialRepZModTwo, signRepZModTwo], fun X _ => ?_⟩
    rcases zmodTwo_iso_of_simple X with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  finrank_end_tensorUnit := fdRep_finrank_end_unit

/-- The sign line is not isomorphic to the trivial line, so `Rep_ℚ(ℤ/2)` has rank two:
the generator acts by `-1` on one and by `1` on the other. -/
theorem not_nonempty_iso_sign_trivial :
    ¬ Nonempty (signRepZModTwo ≅ trivialRepZModTwo) := by
  rintro ⟨e⟩
  have h := congrArg (fun t => t.hom.hom (1 : ℚ)) (e.hom.comm (ofAdd 1))
  simp only [signRep, Representation.trivial] at h
  change e.hom.hom.hom (-(1 : ℚ)) = e.hom.hom.hom 1 at h
  rw [map_neg] at h
  have h1 : e.hom.hom.hom (1 : ℚ) = 0 := by linarith
  have h2 := congrArg (fun t => t.hom.hom.hom (1 : ℚ)) e.hom_inv_id
  simp only at h2
  change e.inv.hom.hom.hom (e.hom.hom.hom 1) = 1 at h2
  rw [h1, map_zero] at h2
  exact zero_ne_one h2

end RepZModTwo

end RT.Witnesses.CategoryTheory.Monoidal.Fusion.BraidedAutoequivalence
