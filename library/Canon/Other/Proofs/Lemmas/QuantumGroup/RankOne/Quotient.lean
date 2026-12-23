import Canon.Other.Proofs.Category.NegligibleQuotient
import Canon.Other.Proofs.Lemmas.Category.Split.Semisimple
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.ClebschGordan
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.Tilting
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylPivotTrace
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

/-!
# Simple Weyl modules in the quotient of tilting modules of quantum `sl₂`

When `[ℓ]` is the first vanishing quantum integer, the images of the Weyl modules of weights below
`ℓ - 1` in the quotient by negligible morphisms have scalar endomorphisms and no maps between
different ones, the one of weight `ℓ - 1` vanishes, and the span of the composites through them is
stable under tensoring with the module of weight one.

## Main results

* `Canon.LusztigSpecialisation.weylTilting`, `weylClass`
* `Canon.LusztigSpecialisation.rankOneSplits_weylTilting`, `RankOneSplits.tensor_one`
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace Canon.LusztigSpecialisation

open CartanDatum (typeA)
open FourthRoot (kGen)

variable {k : Type} [Field k] [CharZero k] {ζ : kˣ}

attribute [local instance] rankOneRightRigid rankOnePivotal

/-- The trace of the identity of a Weyl module is a quantum integer. -/
lemma catTrace_smul_id_weyl (n : ℕ) (h : tiltingModules (typeA 1) ζ (rankOneWeyl ζ n)) (c : k) :
    ((catTrace (c • 𝟙 (⟨rankOneWeyl ζ n, h⟩ : RankOneTilting ζ))).hom.hom.hom.hom (1 : k) : k) =
      c * qNat ζ (n + 1) := by
  refine (FourthRoot.catTrace_apply (X := rankOneWeyl ζ n) (c • 𝟙 _)).trans ?_
  rw [show (Algebra.lsmul k k (rankOneWeyl ζ n) (kGen ζ) *
      (c • 𝟙 (rankOneWeyl ζ n)).hom.hom.hom : Module.End k (rankOneWeyl ζ n)) =
      c • Algebra.lsmul k k (rankOneWeyl ζ n) (kGen ζ) from
    LinearMap.ext fun x => map_smul (Algebra.lsmul k k (rankOneWeyl ζ n) (kGen ζ)) c x,
    map_smul, smul_eq_mul, ← FourthRoot.pivotalElement_eq]
  congr 1
  exact trace_pivotalElement_weylModule_A1 ζ (fun _ => n)

variable {ℓ : ℕ} (hne : ∀ m, m + 1 < ℓ → qNat ζ (m + 1) ≠ 0)

/-- A Weyl module of weight below `ℓ` as a tilting module. -/
def weylTilting (j : ℕ) (hj : j < ℓ) : RankOneTilting ζ :=
  ⟨rankOneWeyl ζ j, tiltingModules_rankOneWeyl fun m hm => hne m (by omega)⟩

lemma hom_weylTilting_eq_zero {i j : ℕ} (hi : i < ℓ) (hj : j < ℓ) (hij : i ≠ j)
    (f : weylTilting hne i hi ⟶ weylTilting hne j hj) : f = 0 :=
  ObjectProperty.hom_ext _ (hom_rankOneWeyl_eq_zero (fun m hm => hne m (by omega)) hij f.hom)

lemma hom_weylTilting_eq_smul {j : ℕ} (hj : j < ℓ)
    (f : weylTilting hne j hj ⟶ weylTilting hne j hj) : ∃ c : k, f = c • 𝟙 _ := by
  obtain ⟨c, hc⟩ := hom_rankOneWeyl_eq_smul (fun m hm => hne m (by omega)) f.hom
  exact ⟨c, ObjectProperty.hom_ext _ hc⟩

/-- An endomorphism of a Weyl module below `ℓ` is negligible only as a multiple of the vanishing
quantum integer. -/
lemma isNegligible_id_weylTilting_iff {j : ℕ} (hj : j < ℓ) :
    IsNegligible (𝟙 (weylTilting hne j hj)) ↔ qNat ζ (j + 1) = 0 := by
  refine ⟨fun h => ?_, fun h g => ?_⟩
  · have h1 := congrArg (fun φ => (φ.hom.hom.hom.hom (1 : k) : k))
      (h ((1 : k) • 𝟙 (weylTilting hne j hj)))
    rw [Category.comp_id] at h1
    exact (one_mul (qNat ζ (j + 1))).symm.trans ((catTrace_smul_id_weyl j _ 1).symm.trans h1)
  · obtain ⟨c, rfl⟩ := hom_weylTilting_eq_smul hne hj g
    rw [Category.comp_id]
    refine ObjectProperty.hom_ext _ (FinDimModule.hom_ext (FGModuleCat.hom_ext
      (LinearMap.ext_ring ?_)))
    refine (catTrace_smul_id_weyl j _ c).trans ?_
    rw [h, mul_zero]
    rfl

/-- The class of a Weyl module of weight at most `ℓ - 2` in the quotient. -/
def weylClass (a : Fin (ℓ - 1)) : NegligibleQuotient (RankOneTilting ζ) :=
  (NegligibleQuotient.functor (RankOneTilting ζ)).obj
    (weylTilting hne a (lt_of_lt_of_le a.2 (Nat.sub_le ℓ 1)))

lemma hom_weylClass_eq_zero {a b : Fin (ℓ - 1)} (hab : a ≠ b)
    (f : weylClass hne a ⟶ weylClass hne b) : f = 0 := by
  obtain ⟨g, rfl⟩ := (NegligibleQuotient.functor (RankOneTilting ζ)).map_surjective f
  rw [hom_weylTilting_eq_zero hne _ _ (fun h => hab (Fin.ext h)) g]
  exact (NegligibleQuotient.functor (RankOneTilting ζ)).map_zero _ _

lemma hom_weylClass_eq_smul {a : Fin (ℓ - 1)} (f : weylClass hne a ⟶ weylClass hne a) :
    ∃ c : k, f = c • 𝟙 _ := by
  obtain ⟨g, rfl⟩ := (NegligibleQuotient.functor (RankOneTilting ζ)).map_surjective f
  obtain ⟨c, rfl⟩ := hom_weylTilting_eq_smul hne _ g
  exact ⟨c, rfl⟩

lemma id_weylClass_ne_zero (a : Fin (ℓ - 1)) : 𝟙 (weylClass hne a) ≠ 0 := fun h => by
  have h' : (NegligibleQuotient.functor (RankOneTilting ζ)).map
      (𝟙 (weylTilting hne a (lt_of_lt_of_le a.2 (Nat.sub_le ℓ 1)))) =
      (NegligibleQuotient.functor (RankOneTilting ζ)).map 0 :=
    h.trans ((NegligibleQuotient.functor (RankOneTilting ζ)).map_zero _ _).symm
  rw [NegligibleQuotient.map_eq_map_iff, sub_zero, isNegligible_id_weylTilting_iff] at h'
  exact hne a (by omega) h'

/-- The identity of an object is, up to negligible morphisms, a combination of composites through
the Weyl modules of weight at most `ℓ - 2`. -/
def RankOneSplits (X : RankOneTilting ζ) : Prop :=
  𝟙 ((NegligibleQuotient.functor (RankOneTilting ζ)).obj X) ∈ Submodule.span k
    {f | ∃ a, ∃ u : (NegligibleQuotient.functor (RankOneTilting ζ)).obj X ⟶ weylClass hne a,
      ∃ v : weylClass hne a ⟶ (NegligibleQuotient.functor (RankOneTilting ζ)).obj X, u ≫ v = f}

variable {hne}

lemma RankOneSplits.comp_mem {P X : RankOneTilting ζ} (h : RankOneSplits hne X) (u : P ⟶ X)
    (v : X ⟶ P) :
    (NegligibleQuotient.functor (RankOneTilting ζ)).map (u ≫ v) ∈ Submodule.span k
      {f | ∃ a, ∃ u : (NegligibleQuotient.functor (RankOneTilting ζ)).obj P ⟶ weylClass hne a,
        ∃ v : weylClass hne a ⟶ (NegligibleQuotient.functor (RankOneTilting ζ)).obj P,
          u ≫ v = f} := by
  let F := NegligibleQuotient.functor (RankOneTilting ζ)
  suffices ∀ g ∈ Submodule.span k {f | ∃ a, ∃ u : F.obj X ⟶ weylClass hne a,
      ∃ v : weylClass hne a ⟶ F.obj X, u ≫ v = f},
      F.map u ≫ g ≫ F.map v ∈ Submodule.span k {f | ∃ a, ∃ u : F.obj P ⟶ weylClass hne a,
        ∃ v : weylClass hne a ⟶ F.obj P, u ≫ v = f} by
    have h1 := this _ h
    rwa [Category.id_comp, ← F.map_comp] at h1
  intro g hg
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨a, x, y, rfl⟩ := hg
    exact Submodule.subset_span ⟨a, F.map u ≫ x, y ≫ F.map v, by simp⟩
  | zero => simp
  | add g g' _ _ hg hg' => simpa using add_mem hg hg'
  | smul c g _ hg => simpa using Submodule.smul_mem _ c hg

lemma RankOneSplits.of_iso {X Y : RankOneTilting ζ} (h : RankOneSplits hne X) (e : X ≅ Y) :
    RankOneSplits hne Y := by
  rw [RankOneSplits, ← CategoryTheory.Functor.map_id, ← e.inv_hom_id]
  exact h.comp_mem _ _

variable (hne) in
/-- The Weyl modules of weight below `ℓ` split, the one of weight `ℓ - 1` being negligible. -/
lemma rankOneSplits_weylTilting (hzero : qNat ζ ℓ = 0) (j : ℕ) (hj : j < ℓ) :
    RankOneSplits hne (weylTilting hne j hj) := by
  rcases lt_or_ge j (ℓ - 1) with h | h
  · exact Submodule.subset_span ⟨⟨j, h⟩, 𝟙 _, 𝟙 _, Category.id_comp _⟩
  · have h0 : IsNegligible (𝟙 (weylTilting hne j hj) - 0) := by
      rw [sub_zero, isNegligible_id_weylTilting_iff, show j + 1 = ℓ by omega, hzero]
    rw [RankOneSplits, ← CategoryTheory.Functor.map_id,
      (NegligibleQuotient.map_eq_map_iff _ _).2 h0, Functor.map_zero]
    exact zero_mem _

variable (hne) in
/-- A tensor product of the module of weight one with a Weyl module of weight below `ℓ - 1`
splits. -/
lemma rankOneSplits_one_tensor (hzero : qNat ζ ℓ = 0) (h1 : 1 < ℓ) (j : ℕ) (hj : j + 1 < ℓ) :
    RankOneSplits hne (weylTilting hne 1 h1 ⊗ weylTilting hne j (by omega)) := by
  rcases j with _ | j
  · let e : weylTilting hne 1 h1 ⊗ weylTilting hne 0 (by omega) ≅ weylTilting hne 1 h1 :=
      ObjectProperty.isoMk _ (whiskerLeftIso (rankOneWeyl ζ 1) (rankOneWeylZeroIso ζ) ≪≫ ρ_ _)
    exact (rankOneSplits_weylTilting hne hzero 1 h1).of_iso e.symm
  · obtain ⟨i₀, p₀, i₂, p₂, -, -, htot⟩ :=
      exists_clebschGordan (ζ := ζ) (j := j) fun m hm => hne m (by omega)
    let P : RankOneTilting ζ := weylTilting hne 1 h1 ⊗ weylTilting hne (j + 1) (by omega)
    let A : RankOneTilting ζ := weylTilting hne j (by omega)
    let B : RankOneTilting ζ := weylTilting hne (j + 2) (by omega)
    let a₀ : P ⟶ A := ObjectProperty.homMk p₀
    let b₀ : A ⟶ P := ObjectProperty.homMk i₀
    let a₂ : P ⟶ B := ObjectProperty.homMk p₂
    let b₂ : B ⟶ P := ObjectProperty.homMk i₂
    have hid : a₀ ≫ b₀ + a₂ ≫ b₂ = 𝟙 P := ObjectProperty.hom_ext _ htot
    rw [RankOneSplits, ← CategoryTheory.Functor.map_id]
    show (NegligibleQuotient.functor (RankOneTilting ζ)).map (𝟙 P) ∈ _
    rw [← hid, Functor.map_add]
    exact add_mem ((rankOneSplits_weylTilting hne hzero j (by omega)).comp_mem a₀ b₀)
      ((rankOneSplits_weylTilting hne hzero (j + 2) (by omega)).comp_mem a₂ b₂)

variable [IsSpherical (RankOneTilting ζ)]

/-- Tensoring with the module of weight one keeps splitting. -/
lemma RankOneSplits.tensor_one (hzero : qNat ζ ℓ = 0) (h1 : 1 < ℓ) {X : RankOneTilting ζ}
    (h : RankOneSplits hne X) : RankOneSplits hne (weylTilting hne 1 h1 ⊗ X) := by
  let F := NegligibleQuotient.functor (RankOneTilting ζ)
  let V := F.obj (weylTilting hne 1 h1)
  suffices ∀ g ∈ Submodule.span k {f | ∃ a, ∃ u : F.obj X ⟶ weylClass hne a,
      ∃ v : weylClass hne a ⟶ F.obj X, u ≫ v = f},
      V ◁ g ∈ Submodule.span k {f | ∃ a,
        ∃ u : F.obj (weylTilting hne 1 h1 ⊗ X) ⟶ weylClass hne a,
        ∃ v : weylClass hne a ⟶ F.obj (weylTilting hne 1 h1 ⊗ X), u ≫ v = f} by
    have h2 := this _ h
    rwa [MonoidalCategory.whiskerLeft_id] at h2
  intro g hg
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨a, x, y, rfl⟩ := hg
    obtain ⟨x', rfl⟩ := F.map_surjective x
    obtain ⟨y', rfl⟩ := F.map_surjective y
    have := (rankOneSplits_one_tensor hne hzero h1 a (by have := a.2; omega)).comp_mem
      (weylTilting hne 1 h1 ◁ x') (weylTilting hne 1 h1 ◁ y')
    rw [← MonoidalCategory.whiskerLeft_comp] at this
    exact (congrArg (fun z => V ◁ z) (F.map_comp x' y')).symm ▸ this
  | zero => rw [MonoidalPreadditive.whiskerLeft_zero]; exact zero_mem _
  | add g g' _ _ hg hg' => rw [MonoidalPreadditive.whiskerLeft_add]; exact add_mem hg hg'
  | smul c g _ hg => rw [MonoidalLinear.whiskerLeft_smul]; exact Submodule.smul_mem _ c hg

omit [IsSpherical (RankOneTilting ζ)] in
/-- The quotient of tilting modules of quantum `sl₂` has finite biproducts. -/
theorem hasFiniteBiproducts_rankOneQuotient :
    HasFiniteBiproducts (NegligibleQuotient (RankOneTilting ζ)) := by
  let F := NegligibleQuotient.functor (RankOneTilting ζ)
  have : HasBinaryBiproducts (NegligibleQuotient (RankOneTilting ζ)) := ⟨fun X Y => by
    obtain ⟨W, inl, inr, fst, snd, h₁, h₂, h₃, h₄, htot⟩ := exists_rankOneBiproduct X.as Y.as
    let b : BinaryBicone X Y :=
      { pt := F.obj W
        fst := F.map fst
        snd := F.map snd
        inl := F.map inl
        inr := F.map inr
        inl_fst := congrArg F.map h₁
        inl_snd := (congrArg F.map h₃).trans (F.map_zero _ _)
        inr_fst := (congrArg F.map h₄).trans (F.map_zero _ _)
        inr_snd := congrArg F.map h₂ }
    exact HasBinaryBiproduct.mk ⟨b, isBinaryBilimitOfTotal b (by
      rw [← F.map_comp, ← F.map_comp, ← F.map_add, htot]; rfl)⟩⟩
  have hZ : tiltingModules (typeA 1) ζ
      (FinDimModule.of k (LusztigSpecialisation (typeA 1) ζ) PUnit) := by
    have : ∀ S T : Submodule (LusztigSpecialisation (typeA 1) ζ) PUnit, S = T :=
      fun _ _ => Subsingleton.elim _ _
    exact ⟨Submodule.eq_top_iff'.2 fun x => by
        rw [Subsingleton.elim (α := PUnit) x 0]; exact zero_mem _,
      ⟨0, fun _ => ⊥, rfl, this _ _, fun j => j.elim0⟩,
      ⟨0, fun _ => ⊥, rfl, this _ _, fun j => j.elim0⟩⟩
  let Z : RankOneTilting ζ := ⟨_, hZ⟩
  have hZ0 : 𝟙 Z = 0 := ObjectProperty.hom_ext _ (FinDimModule.hom_ext (FGModuleCat.hom_ext
    (LinearMap.ext fun x => Subsingleton.elim (α := PUnit) _ _)))
  have : HasZeroObject (NegligibleQuotient (RankOneTilting ζ)) :=
    ⟨⟨F.obj Z, (IsZero.iff_id_eq_zero _).2 ((congrArg F.map hZ0).trans (F.map_zero _ _))⟩⟩
  have : HasFiniteProducts (NegligibleQuotient (RankOneTilting ζ)) :=
    hasFiniteProducts_of_has_binary_and_terminal
  exact HasFiniteBiproducts.of_hasFiniteProducts

end Canon.LusztigSpecialisation

end
