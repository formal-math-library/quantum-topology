import Canon.AlgebraicTopology.TQFT.ModularObject.InternalStringDiagram
import Canon.AlgebraicTopology.TQFT.ModularObject.InternalStringDiagram.Sanity
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.RepresentationTheory.FDRep
import Mathlib.RepresentationTheory.FinGroupCharZero
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

noncomputable section

universe u

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory TensorProduct

namespace QT.Witnesses.AlgebraicTopology.TQFT.ModularObject.InternalStringDiagram

open Limits Module

attribute [local instance] Abelian.hasFiniteBiproducts

section Schur

variable {k : Type u} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [Preadditive C]
  [Linear k C] [HasKernels C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]

/-- An isomorphism between simple objects is a nonzero morphism. -/
theorem iso_hom_ne_zero {X Y : C} [Simple X] (φ : X ≅ Y) : φ.hom ≠ 0 := fun h =>
  id_nonzero X (by rw [← φ.hom_inv_id, h, Limits.zero_comp])

variable (k) in
/-- The basis of `Hom(X, Y)` between simple objects indexed by `{* | p}`, where `p` holds
exactly when `X ≅ Y`: the chosen isomorphism `φ` if `p`, the empty basis of `0` otherwise. -/
def homBasis {X Y : C} [Simple X] [Simple Y] (p : Prop) [Decidable p] (φ : p → (X ≅ Y))
    (hn : ¬ p → ¬ Nonempty (X ≅ Y)) : Basis {_u : Unit // p} k (X ⟶ Y) :=
  if h : p then
    (CategoryTheory.InternalStringDiagramSanity.basisOfFinrankOne (φ h).hom
      (iso_hom_ne_zero (φ h))
      ((finrank_hom_simple_simple_eq_one_iff k X Y).2 ⟨φ h⟩)).reindex
      (Equiv.subtypeUnivEquiv (fun _ => h)).symm
  else
    haveI : IsEmpty {_u : Unit // p} := ⟨fun u => h u.2⟩
    haveI : Subsingleton (X ⟶ Y) := ⟨fun f g => by
      have h0 (f : X ⟶ Y) : f = 0 := by
        by_contra hf
        haveI := isIso_of_hom_simple hf
        exact hn h ⟨asIso f⟩
      rw [h0 f, h0 g]⟩
    Basis.empty _

theorem homBasis_apply {X Y : C} [Simple X] [Simple Y] (p : Prop) [Decidable p]
    (φ : p → (X ≅ Y)) (hn : ¬ p → ¬ Nonempty (X ≅ Y)) (r : {_u : Unit // p}) :
    homBasis k p φ hn r = (φ r.2).hom := by
  unfold homBasis
  rw [dif_pos r.2, Basis.reindex_apply,
    CategoryTheory.InternalStringDiagramSanity.basisOfFinrankOne_apply]

end Schur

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

/-- `Rep_ℂ(G)` is rigid: right duals, and left duals through the braiding. -/
instance fdRepRigid : RigidCategory (FDRep ℂ G) :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

/-- Isomorphic representations have the same dimension. -/
theorem fdRep_finrank_eq_of_iso {X Y : FDRep ℂ G} (e : X ≅ Y) :
    finrank ℂ X = finrank ℂ Y :=
  (FDRep.isoToLinearEquiv e).finrank_eq

/-- `dim (Y ⊞ Z) = dim Y + dim Z` in `Rep_ℂ(G)`. -/
theorem fdRep_finrank_biprod (Y Z : FDRep ℂ G) :
    finrank ℂ (Y ⊞ Z : FDRep ℂ G) = finrank ℂ Y + finrank ℂ Z := by
  let F := forget₂ (FGModuleCat ℂ) (ModuleCat ℂ)
  have := preservesBinaryBiproducts_of_preservesBiproducts (Action.forget (FGModuleCat ℂ) G)
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  let e := F.mapIso ((Action.forget (FGModuleCat ℂ) G).mapBiprod Y Z) ≪≫ F.mapBiprod _ _ ≪≫
    ModuleCat.biprodIsoProd _ _
  have h : finrank ℂ (Y ⊞ Z : FDRep ℂ G) = finrank ℂ (Y × Z) := e.toLinearEquiv.finrank_eq
  rw [h, Module.finrank_prod]

/-- A representation of dimension `0` is a zero object. -/
theorem fdRep_isZero_of_finrank_eq_zero {X : FDRep ℂ G} (h : finrank ℂ X = 0) : IsZero X := by
  have : Subsingleton X := Module.finrank_zero_iff.1 h
  rw [IsZero.iff_id_eq_zero]
  ext x
  exact Subsingleton.elim _ _

/-- The source of a nonzero morphism has positive dimension. -/
theorem fdRep_finrank_pos_of_ne_zero {X Y : FDRep ℂ G} (f : Y ⟶ X) (hf : f ≠ 0) :
    0 < finrank ℂ Y := by
  refine Nat.pos_of_ne_zero fun h => hf ?_
  exact (fdRep_isZero_of_finrank_eq_zero h).eq_of_src _ _

/-- A monomorphism of `Rep_ℂ(G)` is injective. -/
theorem fdRep_injective_of_mono {X Y : FDRep ℂ G} (f : Y ⟶ X) [Mono f] :
    Function.Injective f.hom.hom.hom :=
  injective_of_mono ((Action.forget (FGModuleCat ℂ) G).map f)

/-- A monomorphism which is not an isomorphism lowers the dimension. -/
theorem fdRep_finrank_lt_of_mono {X Y : FDRep ℂ G} (f : Y ⟶ X) [Mono f] (hf : ¬ IsIso f) :
    finrank ℂ Y < finrank ℂ X := by
  have hi := fdRep_injective_of_mono f
  refine lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_injective hi) fun h => hf ?_
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).1 hi
  let e := LinearEquiv.ofBijective f.hom.hom.hom ⟨hi, hs⟩
  have : IsIso f.hom := e.toFGModuleCatIso.isIso_hom
  exact Action.isIso_hom_mk f.hom f.comm

/-- A one-dimensional representation is simple. -/
theorem fdRep_simple_of_finrank_eq_one (X : FDRep ℂ G) (h : finrank ℂ X = 1) : Simple X where
  mono_isIso_iff_nonzero {Y} f _ := by
    constructor
    · intro hi hf
      subst hf
      have h0 : IsZero X := by
        rw [IsZero.iff_id_eq_zero, ← IsIso.inv_hom_id (0 : Y ⟶ X), Limits.comp_zero]
      have : Subsingleton X := by
        refine ⟨fun x y => ?_⟩
        have e := (IsZero.iff_id_eq_zero _).1 h0
        have hx : x = 0 := congrArg (fun t => t.hom.hom.hom x) e
        have hy : y = 0 := congrArg (fun t => t.hom.hom.hom y) e
        rw [hx, hy]
      rw [finrank_zero_of_subsingleton] at h
      exact zero_ne_one h
    · intro hf
      by_contra hi
      have := fdRep_finrank_lt_of_mono f hi
      exact hf ((fdRep_isZero_of_finrank_eq_zero (by omega)).eq_of_src _ _)

/-- `dim (X ⊗ Y) = dim X · dim Y` in `Rep_ℂ(G)`. -/
theorem fdRep_finrank_tensor (X Y : FDRep ℂ G) :
    finrank ℂ (X ⊗ Y : FDRep ℂ G) = finrank ℂ X * finrank ℂ Y :=
  Module.finrank_tensorProduct (R := ℂ) (M := X) (M' := Y)

/-- `G` acts diagonally on `X ⊗ Y`. -/
theorem fdRep_tensor_ρ_tmul (X Y : FDRep ℂ G) (g : G) (x : X) (y : Y) :
    (X ⊗ Y).ρ g (x ⊗ₜ[ℂ] y) = X.ρ g x ⊗ₜ[ℂ] Y.ρ g y :=
  rfl

/-- `End(𝟙) = ℂ` in `Rep_ℂ(G)`. -/
theorem fdRep_finrank_end_unit : finrank ℂ (𝟙_ (FDRep ℂ G) ⟶ 𝟙_ (FDRep ℂ G)) = 1 := by
  apply le_antisymm
  · refine (LinearMap.finrank_le_finrank_of_injective
      (f := (forget₂ (FDRep ℂ G) (FGModuleCat ℂ)).mapLinearMap ℂ)
      (Functor.map_injective (forget₂ (FDRep ℂ G) (FGModuleCat ℂ)))).trans ?_
    exact ((homUnitEquiv (k := ℂ) (𝟙_ _)).finrank_eq.trans (Module.finrank_self ℂ)).le
  · refine Module.finrank_pos_iff_exists_ne_zero.2 ⟨𝟙 _, fun h => ?_⟩
    exact one_ne_zero (α := ℂ) (congrArg (fun f => f.hom.hom.hom (1 : ℂ)) h)

variable [Finite G]

/-- The order of a finite group is invertible in `ℂ`. -/
instance neZero_card : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩

/-- Helper (Maschke): every object of `Rep_ℂ(G)`, `G` finite, is a finite biproduct of simple
objects, by induction on the dimension (every monomorphism splits, all objects being
injective). -/
theorem fdRep_exists_iso_biproduct_simple (n : ℕ) : ∀ X : FDRep ℂ G, finrank ℂ X = n →
    ∃ (ι : Type) (_ : Fintype ι) (S : ι → FDRep ℂ G),
      (∀ i, Simple (S i)) ∧ Nonempty (X ≅ ⨁ S) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X hX
  by_cases hz : IsZero X
  · refine ⟨Empty, inferInstance, (Empty.elim : Empty → FDRep ℂ G), fun i => i.elim, ⟨hz.iso ?_⟩⟩
    rw [IsZero.iff_id_eq_zero]
    exact biproduct.hom_ext _ _ fun i => i.elim
  by_cases hs : Nonempty (Simple X)
  · exact ⟨Unit, inferInstance, fun _ => X, fun _ => hs.some,
      ⟨(biproductUniqueIso (fun _ : Unit => X)).symm⟩⟩
  obtain ⟨Y, f, _, hf⟩ : ∃ (Y : FDRep ℂ G) (f : Y ⟶ X) (_ : Mono f), ¬ (IsIso f ↔ f ≠ 0) := by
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
  have hZ : finrank ℂ (cokernel f).V < n := by omega
  obtain ⟨κ, _, T, hT, ⟨eZ⟩⟩ := ih _ hZ (cokernel f) rfl
  exact ⟨ι ⊕ κ, inferInstance, Sum.elim S T, fun | .inl i => hS i | .inr j => hT j,
    ⟨e ≪≫ biprod.mapIso eY eZ ≪≫ biprodBiproductSumIso S T⟩⟩

/-- The decomposition into simples, indexed by `Fin n`. -/
theorem fdRep_exists_iso_biproduct_simple_fin (X : FDRep ℂ G) :
    ∃ (n : ℕ) (S : Fin n → FDRep ℂ G), (∀ i, Simple (S i)) ∧ Nonempty (X ≅ ⨁ S) := by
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

/-- The sign representation of `ℤ/2` on `ℂ`: the generator acts by `-1`. -/
def signRep : Representation ℂ (Multiplicative (ZMod 2)) ℂ where
  toFun a := if a = 1 then LinearMap.id else -LinearMap.id
  map_one' := if_pos rfl
  map_mul' a b := by
    rcases zmodTwo_cases a with rfl | rfl <;> rcases zmodTwo_cases b with rfl | rfl <;>
      ext <;> simp [zmodTwo_gen_mul_gen]

/-- The trivial representation `ℂ` of `ℤ/2`. -/
abbrev trivialRepZModTwo : FDRep ℂ (Multiplicative (ZMod 2)) :=
  FDRep.of (Representation.trivial ℂ (Multiplicative (ZMod 2)) ℂ)

/-- The sign representation `ℂ_-` of `ℤ/2`. -/
abbrev signRepZModTwo : FDRep ℂ (Multiplicative (ZMod 2)) := FDRep.of signRep

/-- The morphism `ℂ_χ → X`, `c ↦ c w`, for a vector `w` on which `ℤ/2` acts by `χ`. -/
def lineHom (χ : Representation ℂ (Multiplicative (ZMod 2)) ℂ)
    (X : FDRep ℂ (Multiplicative (ZMod 2))) (w : X) (hw : ∀ a c, X.ρ a (c • w) = χ a c • w) :
    FDRep.of χ ⟶ X where
  hom := FGModuleCat.ofHom (LinearMap.toSpanSingleton ℂ X w)
  comm a := FGModuleCat.hom_ext (LinearMap.ext fun c => (hw a c).symm)

/-- A line `ℂ_χ → X` through a nonzero vector of a simple `X` is an isomorphism. -/
theorem nonempty_iso_of_simple (χ : Representation ℂ (Multiplicative (ZMod 2)) ℂ)
    (X : FDRep ℂ (Multiplicative (ZMod 2))) [Simple X] (w : X) (h0 : w ≠ 0)
    (hw : ∀ a c, X.ρ a (c • w) = χ a c • w) : Nonempty (X ≅ FDRep.of χ) := by
  let f := lineHom χ X w hw
  have : Mono f := ⟨fun u v huv => by
    ext y
    exact smul_left_injective ℂ h0 (congrArg (fun t => t.hom.hom.hom y) huv)⟩
  have hf : f ≠ 0 := fun h =>
    h0 ((one_smul ℂ w).symm.trans (congrArg (fun t => t.hom.hom.hom (1 : ℂ)) h))
  have := (Simple.mono_isIso_iff_nonzero f).2 hf
  exact ⟨(asIso f).symm⟩

/-- Every simple object of `Rep_ℂ(ℤ/2)` is the trivial or the sign line. -/
theorem zmodTwo_iso_of_simple (X : FDRep ℂ (Multiplicative (ZMod 2))) [Simple X] :
    Nonempty (X ≅ trivialRepZModTwo) ∨ Nonempty (X ≅ signRepZModTwo) := by
  obtain ⟨x, hx⟩ : ∃ x : X, x ≠ 0 := by
    by_contra! h
    exact id_nonzero X (by ext x; exact h x)
  have hgg (v : X) : X.ρ (ofAdd 1) (X.ρ (ofAdd 1) v) = v := by
    rw [← Module.End.mul_apply, ← map_mul, zmodTwo_gen_mul_gen, map_one, Module.End.one_apply]
  by_cases hp : x + X.ρ (ofAdd 1) x = 0
  · right
    refine nonempty_iso_of_simple signRep X (x - X.ρ (ofAdd 1) x) (fun h => hx ?_) ?_
    · have h2 : (2 : ℂ) • x = (x + X.ρ (ofAdd 1) x) + (x - X.ρ (ofAdd 1) x) := by module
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

/-- `Rep_ℂ(ℤ/2)` is a fusion category, with simple objects the trivial and sign lines
(Maschke: every object is a finite biproduct of simples). -/
instance isFusionCategory_repZModTwo :
    IsFusionCategory ℂ (FDRep ℂ (Multiplicative (ZMod 2))) where
  finiteDimensional_hom _ _ := inferInstance
  exists_iso_biproduct_simple := fdRep_exists_iso_biproduct_simple_fin
  exists_simple_representatives := by
    refine ⟨2, ![trivialRepZModTwo, signRepZModTwo], fun X _ => ?_⟩
    rcases zmodTwo_iso_of_simple X with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  finrank_end_tensorUnit := fdRep_finrank_end_unit

/-- The sign line is not isomorphic to the trivial line: the generator acts by `-1` on
one and by `1` on the other. -/
theorem not_nonempty_iso_sign_trivial :
    ¬ Nonempty (signRepZModTwo ≅ trivialRepZModTwo) := by
  rintro ⟨e⟩
  have h := congrArg (fun t => t.hom.hom (1 : ℂ)) (e.hom.comm (ofAdd 1))
  simp only [signRep, Representation.trivial] at h
  change e.hom.hom.hom (-(1 : ℂ)) = e.hom.hom.hom 1 at h
  rw [map_neg, neg_eq_iff_add_eq_zero, ← two_mul, mul_eq_zero] at h
  have h1 : e.hom.hom.hom (1 : ℂ) = 0 := h.resolve_left two_ne_zero
  have h2 := congrArg (fun t => t.hom.hom.hom (1 : ℂ)) e.hom_inv_id
  simp only at h2
  change e.inv.hom.hom.hom (e.hom.hom.hom 1) = 1 at h2
  rw [h1, map_zero] at h2
  exact zero_ne_one h2

/-- The simple objects of `Rep_ℂ(ℤ/2)`, indexed by `ℤ/2`: `L_0` the trivial line (the unit),
`L_1` the sign line. -/
def lineObj (i : ZMod 2) : FDRep ℂ (Multiplicative (ZMod 2)) :=
  (![trivialRepZModTwo, signRepZModTwo] : Fin 2 → FDRep ℂ (Multiplicative (ZMod 2))) i

/-- The trivial line is the monoidal unit. -/
def trivialUnitIso : trivialRepZModTwo ≅ 𝟙_ (FDRep ℂ (Multiplicative (ZMod 2))) :=
  Action.mkIso (Iso.refl _) (fun _ => rfl)

/-- The vector `1 ⊗ 1` of `ℂ ⊗ ℂ` is nonzero. -/
theorem one_tmul_one_ne_zero : (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ) ≠ 0 := fun h => one_ne_zero (α := ℂ) (by
  simpa using congrArg (TensorProduct.lid ℂ ℂ) h)

/-- The tensor product of two lines `ℂ_χ ⊗ ℂ_ψ` is the line `ℂ_θ` when `χ ψ = θ`. -/
theorem line_tensor_iso (χ ψ θ : Representation ℂ (Multiplicative (ZMod 2)) ℂ)
    (h : ∀ a, χ a 1 * ψ a 1 = θ a 1) : Nonempty (FDRep.of χ ⊗ FDRep.of ψ ≅ FDRep.of θ) := by
  haveI : Simple (FDRep.of χ ⊗ FDRep.of ψ) := fdRep_simple_of_finrank_eq_one _ (by
    rw [fdRep_finrank_tensor]
    exact (congrArg₂ (· * ·) (Module.finrank_self ℂ) (Module.finrank_self ℂ)).trans (one_mul 1))
  refine nonempty_iso_of_simple θ _ ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) one_tmul_one_ne_zero ?_
  intro a c
  rw [map_smul]
  erw [fdRep_tensor_ρ_tmul]
  show c • ((χ a 1) ⊗ₜ[ℂ] (ψ a 1) : ℂ ⊗[ℂ] ℂ) = θ a c • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))
  have hx : (χ a 1) ⊗ₜ[ℂ] (ψ a 1) = (χ a 1 * ψ a 1) • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) := by
    rw [← smul_tmul_smul, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  have hθ : θ a c = c * θ a 1 := by rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [hx, h, hθ, smul_smul]

/-- `1 ⊗ 1 ≅ 1`. -/
theorem trivial_tensor_trivial :
    Nonempty (trivialRepZModTwo ⊗ trivialRepZModTwo ≅ trivialRepZModTwo) :=
  line_tensor_iso _ _ _ fun _ => by simp

/-- `1 ⊗ sgn ≅ sgn`. -/
theorem trivial_tensor_sign : Nonempty (trivialRepZModTwo ⊗ signRepZModTwo ≅ signRepZModTwo) :=
  line_tensor_iso _ _ _ fun _ => by simp

/-- `sgn ⊗ 1 ≅ sgn`. -/
theorem sign_tensor_trivial : Nonempty (signRepZModTwo ⊗ trivialRepZModTwo ≅ signRepZModTwo) :=
  line_tensor_iso _ _ _ fun _ => by simp

/-- `sgn ⊗ sgn ≅ 1`. -/
theorem sign_tensor_sign : Nonempty (signRepZModTwo ⊗ signRepZModTwo ≅ trivialRepZModTwo) :=
  line_tensor_iso _ _ _ fun a => by
    rcases zmodTwo_cases a with rfl | rfl
    · simp [signRep]
    · simp [signRep, zmodTwo_gen_ne_one]

/-- Each line `L_i` is one-dimensional. -/
theorem finrank_lineObj (i : ZMod 2) : finrank ℂ (lineObj i) = 1 := by
  fin_cases i <;> exact Module.finrank_self ℂ

instance simple_lineObj (i : ZMod 2) : Simple (lineObj i) :=
  fdRep_simple_of_finrank_eq_one _ (finrank_lineObj i)

/-- Each tensor product `L_i ⊗ L_j` is one-dimensional. -/
theorem finrank_lineObj_tensor (i j : ZMod 2) :
    finrank ℂ (lineObj i ⊗ lineObj j : FDRep ℂ (Multiplicative (ZMod 2))) = 1 := by
  rw [fdRep_finrank_tensor, finrank_lineObj, finrank_lineObj]

instance simple_lineObj_tensor (i j : ZMod 2) : Simple (lineObj i ⊗ lineObj j) :=
  fdRep_simple_of_finrank_eq_one _ (finrank_lineObj_tensor i j)

/-- Distinct indices give non-isomorphic lines. -/
theorem lineObj_distinct (i j : ZMod 2) (h : Nonempty (lineObj i ≅ lineObj j)) : i = j := by
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd ⟨h.some.symm⟩ not_nonempty_iso_sign_trivial
  · exact absurd h not_nonempty_iso_sign_trivial
  · rfl

/-- The fusion rule `L_i ⊗ L_j ≅ L_{i+j}`. -/
theorem lineObj_tensor_iso (i j : ZMod 2) :
    Nonempty (lineObj i ⊗ lineObj j ≅ lineObj (i + j)) := by
  fin_cases i <;> fin_cases j
  · exact trivial_tensor_trivial
  · exact trivial_tensor_sign
  · exact sign_tensor_trivial
  · exact sign_tensor_sign

/-- The chosen isomorphism `L_i ⊗ L_j ≅ L_l` when `i + j = l`. -/
def lineTensorIso (i j l : ZMod 2) (h : i + j = l) : lineObj i ⊗ lineObj j ≅ lineObj l :=
  (lineObj_tensor_iso i j).some ≪≫ eqToIso (congrArg lineObj h)

/-- `L_i ⊗ L_j ≇ L_l` when `i + j ≠ l`. -/
theorem not_nonempty_lineTensorIso (i j l : ZMod 2) (h : ¬ i + j = l) :
    ¬ Nonempty (lineObj i ⊗ lineObj j ≅ lineObj l) := fun ⟨φ⟩ =>
  h (lineObj_distinct _ _ ⟨(lineObj_tensor_iso i j).some.symm ≪≫ φ⟩)

/-- `L_l ≇ L_i ⊗ L_j` when `i + j ≠ l`. -/
theorem not_nonempty_lineTensorIso' (i j l : ZMod 2) (h : ¬ i + j = l) :
    ¬ Nonempty (lineObj l ≅ lineObj i ⊗ lineObj j) := fun ⟨φ⟩ =>
  not_nonempty_lineTensorIso i j l h ⟨φ.symm⟩

end RepZModTwo

/-- Model (DSPS, Dualizable tensor categories, §2.6.2, p. 53): the basis data of the rank-two
fusion category `Vec_{ℤ/2} ≃ Rep_ℂ(ℤ/2)` over `ℂ`. Simple objects `L_0 = 1` (the trivial line,
the unit) and `L_1 = sgn` (the sign line), indexed by `ℤ/2`; `I(i,j;l)` a point iff
`i + j = l` and empty otherwise; `e` the chosen isomorphism `L_i ⊗ L_j ≅ L_{i+j}` and `ê` its
inverse, so `e ∘ ê = id`. -/
def vecZModTwoBasisData : FusionBasisData ℂ (FDRep ℂ (Multiplicative (ZMod 2))) where
  ι := ZMod 2
  L := lineObj
  simple := simple_lineObj
  unitIndex := 0
  unit_eq := rfl
  exhaustive X _ := by
    rcases zmodTwo_iso_of_simple X with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  distinct := lineObj_distinct
  R i j l := {_u : Unit // i + j = l}
  e i j l := homBasis ℂ (i + j = l) (lineTensorIso i j l) (not_nonempty_lineTensorIso i j l)
  eHat i j l := homBasis ℂ (i + j = l) (fun h => (lineTensorIso i j l h).symm)
    (not_nonempty_lineTensorIso' i j l)
  eHat_comp_e i j l r s := by
    rw [homBasis_apply, homBasis_apply, if_pos (Subsingleton.elim r s)]
    exact Iso.inv_hom_id _

/-- Test (rank two): the two simple objects `L_0 = 1` and `L_1 = sgn` of the model are not
isomorphic. -/
theorem vecZModTwoBasisData_rank_two :
    ¬ Nonempty (vecZModTwoBasisData.L (0 : ZMod 2) ≅
      vecZModTwoBasisData.L (1 : ZMod 2)) := fun h =>
  absurd (lineObj_distinct 0 1 h) (by decide)

/-- Test (fusion rule `sgn ⊗ sgn = 1`): the multiplicity space `I(1,1;0)` is a point. -/
theorem vecZModTwoBasisData_R_one_one_zero :
    Nonempty (vecZModTwoBasisData.R (1 : ZMod 2) (1 : ZMod 2) (0 : ZMod 2)) :=
  ⟨⟨(), rfl⟩⟩

/-- The multiplicity space `I(1,1;1)` is empty (`sgn ⊗ sgn ≇ sgn`). -/
theorem vecZModTwoBasisData_R_one_one_one :
    IsEmpty (vecZModTwoBasisData.R (1 : ZMod 2) (1 : ZMod 2) (1 : ZMod 2)) :=
  ⟨fun r => absurd r.2 (by decide)⟩

end QT.Witnesses.AlgebraicTopology.TQFT.ModularObject.InternalStringDiagram
