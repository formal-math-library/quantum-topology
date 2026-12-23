import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Circle.BlockBundle
import Canon.Other.Proofs.Lemmas.StateSum.CanonicalElement
import Canon.Other.Proofs.Lemmas.StateSum.Resolution

/-!
# A summed colour absorbs a strand beside it

Two parallel strands are the sum over one strand and a basis and its dual basis. When the coupons
of a basis and of its dual basis are joined along a strand and the colour of this strand is summed
with its dimension, the other strand beside it turns back.

## Main results

* `Canon.StringNet.sum_qdim_smul_joinStrands_splitStrands`: two parallel strands;
* `Canon.StringNet.sum_qdim_smul_absorb`: the absorption.
-/

open CategoryTheory MonoidalCategory ExactPairing

noncomputable section

namespace Canon.StringNet

universe w v u t t'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {ι : Type t} {μ : Type t'} (J : ι → C)

section Coevaluation

open TuraevViro (reverseEnds endsPairing)

variable [PivotalCategory C] {ν : Type*} {G : ν → C}

/-- The coevaluation of one end pointing down. -/
theorem coevaluation_single_false (x : ν) :
    (letI := endsPairing G [(x, false)];
      η_ (endsObject G (reverseEnds [(x, false)])) (endsObject G [(x, false)])) =
      η_ (G x) (G x)ᘁ ⊗≫ 𝟙 ((G x ⊗ 𝟙_ C) ⊗ ((G x)ᘁ ⊗ 𝟙_ C)) := by
  show η_ (𝟙_ C ⊗ G x) ((G x)ᘁ ⊗ 𝟙_ C) ≫
      ((λ_ (G x ⊗ 𝟙_ C)).symm ≪≫ whiskerLeftIso (𝟙_ C) (ρ_ (G x))).inv ▷ ((G x)ᘁ ⊗ 𝟙_ C) = _
  rw [ExactPairing.tensor_coevaluation]
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
    show η_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).inv from rfl]
  monoidal

/-- The coevaluation of one end pointing up. -/
theorem coevaluation_single_true (x : ν) :
    (letI := endsPairing G [(x, true)];
      η_ (endsObject G (reverseEnds [(x, true)])) (endsObject G [(x, true)])) =
      pivotalCoevaluation (G x) ⊗≫ 𝟙 (((G x)ᘁ ⊗ 𝟙_ C) ⊗ (G x ⊗ 𝟙_ C)) := by
  let := exactPairingDualSelf (G x)
  show η_ (𝟙_ C ⊗ (G x)ᘁ) (G x ⊗ 𝟙_ C) ≫
      ((λ_ ((G x)ᘁ ⊗ 𝟙_ C)).symm ≪≫ whiskerLeftIso (𝟙_ C) (ρ_ (G x)ᘁ)).inv ▷ (G x ⊗ 𝟙_ C) = _
  rw [ExactPairing.tensor_coevaluation]
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
    show η_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).inv from rfl,
    show η_ ((G x)ᘁ) (G x) = pivotalCoevaluation (G x) from rfl]
  monoidal

/-- The coevaluation of two ends pointing down: the pairs are nested. -/
theorem coevaluation_pair_false (x y : ν) :
    (letI := endsPairing G [(x, false), (y, false)];
      η_ (endsObject G (reverseEnds [(x, false), (y, false)]))
        (endsObject G [(x, false), (y, false)])) =
      η_ (G y) (G y)ᘁ ⊗≫ G y ◁ η_ (G x) (G x)ᘁ ▷ (G y)ᘁ ⊗≫
        𝟙 ((G y ⊗ G x ⊗ 𝟙_ C) ⊗ ((G x)ᘁ ⊗ (G y)ᘁ ⊗ 𝟙_ C)) := by
  let : ExactPairing (G y ⊗ 𝟙_ C) ((G y)ᘁ ⊗ 𝟙_ C) := endsPairing G [(y, false)]
  have hη : η_ (G y ⊗ 𝟙_ C) ((G y)ᘁ ⊗ 𝟙_ C) =
      η_ (G y) (G y)ᘁ ⊗≫ 𝟙 ((G y ⊗ 𝟙_ C) ⊗ ((G y)ᘁ ⊗ 𝟙_ C)) := coevaluation_single_false y
  show (@ExactPairing.coevaluation C _ _ ((G y ⊗ 𝟙_ C) ⊗ G x) ((G x)ᘁ ⊗ (G y)ᘁ ⊗ 𝟙_ C)
      ExactPairing.tensor) ≫
    ((whiskerLeftIso (G y) (λ_ (G x ⊗ 𝟙_ C)).symm ≪≫ (α_ (G y) (𝟙_ C) (G x ⊗ 𝟙_ C)).symm) ≪≫
      whiskerLeftIso (G y ⊗ 𝟙_ C) (ρ_ (G x))).inv ▷ ((G x)ᘁ ⊗ (G y)ᘁ ⊗ 𝟙_ C) = _
  rw [ExactPairing.tensor_coevaluation, hη]
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv]
  monoidal

end Coevaluation

/-- Two parallel strands joined to one. -/
def joinStrands {α ξ β : ι} (p q r : μ) (f : J α ⊗ J ξ ⟶ J β) :
    endsObject (fun x : μ × ι => J x.2) [((p, α), true), ((q, ξ), true)] ⟶
      endsObject (fun x : μ × ι => J x.2) [((r, β), true)] :=
  J α ◁ (ρ_ (J ξ)).hom ≫ f ≫ (ρ_ (J β)).inv

/-- One strand split to two parallel ones. -/
def splitStrands {α ξ β : ι} (r p q : μ) (f : J β ⟶ J α ⊗ J ξ) :
    endsObject (fun x : μ × ι => J x.2) [((r, β), true)] ⟶
      endsObject (fun x : μ × ι => J x.2) [((p, α), true), ((q, ξ), true)] :=
  (ρ_ (J β)).hom ≫ f ≫ J α ◁ (ρ_ (J ξ)).inv

variable [PivotalCategory C] [Preadditive C] [MonoidalPreadditive C] {k : Type w} [Field k]
  [Linear k C] [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C] [Fintype ι] [DecidableEq ι]
  (hJ : IsCompleteSimpleFamily k J)

include hJ

/-- Two parallel strands are the sum over one strand and dual bases. -/
theorem sum_qdim_smul_joinStrands_splitStrands (α ξ : ι) (p q p' q' r : μ) {κ : ι → Type*}
    [∀ β, Fintype (κ β)] [∀ β, DecidableEq (κ β)]
    (b : ∀ β, Module.Basis (κ β) k (J β ⟶ J α ⊗ J ξ)) :
    ∑ β, qdim k (J β) • ∑ i,
        joinStrands J p q r (StateSum.traceDual (b β) i) ≫ splitStrands J r p' q' (b β i) =
      eqToHom (by rfl) := by
  have h := hJ.sum_qdim_smul_dual_comp (J α ⊗ J ξ) b
  calc
    _ = J α ◁ (ρ_ (J ξ)).hom ≫ (∑ β, qdim k (J β) • ∑ i, StateSum.traceDual (b β) i ≫ b β i) ≫
        J α ◁ (ρ_ (J ξ)).inv := by
      simp only [Preadditive.sum_comp, Preadditive.comp_sum, Linear.comp_smul, Linear.smul_comp]
      refine Finset.sum_congr rfl fun β _ => congrArg (_ • ·) (Finset.sum_congr rfl fun i _ => ?_)
      have hcancel : ∀ {A B D E G H : C} (x : A ⟶ B) (g : B ⟶ D) (e : E ≅ D) (f : D ⟶ G)
          (y : G ⟶ H), (x ≫ g ≫ e.inv) ≫ e.hom ≫ f ≫ y = x ≫ (g ≫ f) ≫ y := by simp
      exact hcancel ..
    _ = _ := by
      rw [h, Category.id_comp, ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id,
        MonoidalCategory.whiskerLeft_id]
      rfl

/-- A basis bent and joined to its dual along a summed colour leaves the turn of the other
strand. -/
theorem sum_qdim_smul_comp_bendR' (β ξ : ι) {κ : ι → Type*}
    [∀ α, Fintype (κ α)] [∀ α, DecidableEq (κ α)]
    (b : ∀ α, Module.Basis (κ α) k (J β ⟶ J α ⊗ J ξ)) :
    ∑ α, qdim k (J α) • ∑ i,
        b α i ≫ StateSum.bendR' (Iso.refl _) (StateSum.traceDual (b α) i) ▷ J ξ =
      (ρ_ (J β)).inv ≫ J β ◁ StateSum.cupL (Iso.refl (J ξ)ᘁ) ≫ (α_ _ _ _).inv := by
  set φ := Iso.refl (J ξ)ᘁ
  let R : (J β ⊗ (J ξ)ᘁ ⟶ J β ⊗ (J ξ)ᘁ) →ₗ[k] (J β ⟶ (J β ⊗ (J ξ)ᘁ) ⊗ J ξ) :=
    { toFun := fun u => (ρ_ (J β)).inv ≫ J β ◁ StateSum.cupL φ ≫ (α_ _ _ _).inv ≫ u ▷ J ξ
      map_add' := fun u v => by simp [MonoidalPreadditive.add_whiskerRight]
      map_smul' := fun c u => by simp }
  have hR : ∀ α (f : J β ⟶ J α ⊗ J ξ) (v : J α ⟶ J β ⊗ (J ξ)ᘁ),
      f ≫ v ▷ J ξ = R (StateSum.bendR φ f ≫ v) := fun α f v => by
    show _ = (ρ_ (J β)).inv ≫ J β ◁ StateSum.cupL φ ≫ (α_ _ _ _).inv ≫ _
    rw [comp_whiskerRight]
    simp only [← Category.assoc]
    congr 1
    symm
    calc
      _ = 𝟙 _ ⊗≫ (J β ◁ StateSum.cupL φ ≫ f ▷ ((J ξ)ᘁ ⊗ J ξ)) ⊗≫
          J α ◁ StateSum.capR φ ▷ J ξ ⊗≫ 𝟙 _ := by
        rw [StateSum.bendR]; monoidal
      _ = 𝟙 _ ⊗≫ f ⊗≫ J α ◁ (J ξ ◁ StateSum.cupL φ ⊗≫ StateSum.capR φ ▷ J ξ) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = f := by rw [StateSum.cupL_capR]; monoidal
  have hid : ∑ α, qdim k (J α) • ∑ i,
      StateSum.bendR φ (b α i) ≫ StateSum.bendR' φ (StateSum.traceDual (b α) i) =
        𝟙 (J β ⊗ (J ξ)ᘁ) := by
    rw [← hJ.sum_qdim_smul_dual_comp (J β ⊗ (J ξ)ᘁ) fun a => Module.finBasis k _]
    refine Finset.sum_congr rfl fun α _ => congrArg (_ • ·) ?_
    exact StateSum.sum_apply_bendR'_traceDual φ (LinearMap.flip (Linear.comp _ _ _)) (b α) _
  simp only [hR, ← map_sum, ← map_smul]
  rw [hid]
  simp [R]

/-- Coupons of dual bases joined along a strand of summed colour turn the other strand back. -/
theorem sum_qdim_smul_absorb (β ξ : ι) (p q q' r r' : μ) {κ : ι → Type*}
    [∀ α, Fintype (κ α)] [∀ α, DecidableEq (κ α)]
    (b : ∀ α, Module.Basis (κ α) k (J β ⟶ J α ⊗ J ξ)) :
    let F : μ × ι → C := fun x => J x.2
    ∑ α, qdim k (J α) • (∑ i,
      ((bundleVector F [((q', ξ), false), ((p, α), false)] [((r', β), true)]
          (joinStrands J p q' r' (StateSum.traceDual (b α) i)) :
        𝟙_ C ⟶ endsObject F ([((r', β), true), ((q', ξ), false)] ++ ([((p, α), false)] ++ []))) ≫
        padEnds F [((r', β), true), ((q', ξ), false)] []
          (Block.bend ((p, α), false) [((q, ξ), true), ((r, β), false)]
            (bundleVector F [((r, β), false)] [((p, α), true), ((q, ξ), true)]
              (splitStrands J r p q (b α i)))) :
        𝟙_ C ⟶ endsObject F [((r', β), true), ((q', ξ), false), ((q, ξ), true), ((r, β), false)])) =
      (bundleVector F [((r, β), false)] [((r', β), true)] (eqToHom (by rfl)) :
        𝟙_ C ⟶ endsObject F ([((r', β), true)] ++ ([] ++ [((r, β), false)]))) ≫
        padEnds F [((r', β), true)] [((r, β), false)] (s := [])
          (bundleVector F [((q, ξ), true)] [((q', ξ), false)] (eqToHom (by rfl))) := by
  intro F
  have h₁ : ∀ α (g : J α ⊗ J ξ ⟶ J β),
      bundleVector F [((q', ξ), false), ((p, α), false)] [((r', β), true)]
          (joinStrands J p q' r' g) =
      η_ (J α) (J α)ᘁ ≫ StateSum.bendR' (Iso.refl _) g ▷ (J α)ᘁ ⊗≫
        𝟙 (J β ⊗ ((J ξ)ᘁ ⊗ ((J α)ᘁ ⊗ 𝟙_ C))) := by
    intro α g
    dsimp only [bundleVector, joinStrands]
    erw [coevaluation_pair_false]
    simp only [tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_inv, Iso.symm_inv]
    rw [StateSum.bendR', StateSum.cupR]
    change (η_ (J α) (J α)ᘁ ⊗≫ J α ◁ η_ (J ξ) (J ξ)ᘁ ▷ (J α)ᘁ ⊗≫
      𝟙 ((J α ⊗ J ξ ⊗ 𝟙_ C) ⊗ ((J ξ)ᘁ ⊗ (J α)ᘁ ⊗ 𝟙_ C))) ≫
      (J α ◁ (ρ_ (J ξ)).hom ≫ g ≫ (ρ_ (J β)).inv) ▷ ((J ξ)ᘁ ⊗ (J α)ᘁ ⊗ 𝟙_ C) ≫
        (α_ (J β) (𝟙_ C) ((J ξ)ᘁ ⊗ (J α)ᘁ ⊗ 𝟙_ C)).hom ≫ J β ◁ (λ_ _).hom = _
    simp only [Iso.refl_inv, MonoidalCategory.whiskerLeft_id, Category.comp_id]
    monoidal
  have h₂ : ∀ α (f : J β ⟶ J α ⊗ J ξ),
      Block.bend (F := F) ((p, α), false) [((q, ξ), true), ((r, β), false)]
          (bundleVector F [((r, β), false)] [((p, α), true), ((q, ξ), true)]
            (splitStrands J r p q f)) =
      (ρ_ (J α)ᘁ).hom ≫ ((ρ_ (J α)ᘁ).inv ≫ (J α)ᘁ ◁ (η_ (J β) (J β)ᘁ ≫ f ▷ (J β)ᘁ) ⊗≫
        ε_ (J α) (J α)ᘁ ▷ (J ξ ⊗ (J β)ᘁ)) ⊗≫ 𝟙 (J ξ ⊗ ((J β)ᘁ ⊗ 𝟙_ C)) := by
    intro α f
    simp only [Block.bend, padEnds, capEnd, SlicedNet.deathMap, bundleVector]
    erw [coevaluation_single_false]
    dsimp only [endsObject, TangleEnd.flip, List.cons_append, List.nil_append,
      tensorListAppendIso_cons, tensorListAppendIso_nil, tensorList_cons, tensorList_nil,
      endObject, signedObject, splitStrands, Bool.not_false, cond_false, cond_true, F]
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
      whiskerLeftIso_inv]
    erw [eqToHom_refl _ rfl, Category.id_comp]
    monoidal
  have h₀ : (bundleVector F [((r, β), false)] [((r', β), true)] (eqToHom (by rfl)) :
        𝟙_ C ⟶ endsObject F ([((r', β), true)] ++ ([] ++ [((r, β), false)]))) ≫
      padEnds F [((r', β), true)] [((r, β), false)] (s := [])
        (bundleVector F [((q, ξ), true)] [((q', ξ), false)] (eqToHom (by rfl))) =
      η_ (J β) (J β)ᘁ ≫ ((ρ_ (J β)).inv ≫ J β ◁ StateSum.cupL (Iso.refl (J ξ)ᘁ) ≫
        (α_ _ _ _).inv) ▷ (J β)ᘁ ⊗≫ 𝟙 (J β ⊗ ((J ξ)ᘁ ⊗ (J ξ ⊗ ((J β)ᘁ ⊗ 𝟙_ C)))) := by
    simp only [bundleVector, padEnds]
    erw [coevaluation_single_false, coevaluation_single_true]
    dsimp only [endsObject, TuraevViro.reverseEnds, TangleEnd.flip, List.cons_append,
      List.nil_append, tensorListAppendIso_cons, tensorListAppendIso_nil, tensorList_cons,
      tensorList_nil, endObject, signedObject, Bool.not_false, Bool.not_true, cond_false,
      cond_true, F]
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
      whiskerLeftIso_inv]
    erw [eqToHom_refl _ rfl, eqToHom_refl _ rfl]
    rw [StateSum.cupL]
    simp only [Iso.refl_inv, id_whiskerRight, Category.comp_id]
    monoidal
  have hsummand : ∀ α (f : J β ⟶ J α ⊗ J ξ) (g : J α ⊗ J ξ ⟶ J β),
      ((bundleVector F [((q', ξ), false), ((p, α), false)] [((r', β), true)]
          (joinStrands J p q' r' g) :
        𝟙_ C ⟶ endsObject F ([((r', β), true), ((q', ξ), false)] ++ ([((p, α), false)] ++ []))) ≫
        padEnds F [((r', β), true), ((q', ξ), false)] []
          (Block.bend ((p, α), false) [((q, ξ), true), ((r, β), false)]
            (bundleVector F [((r, β), false)] [((p, α), true), ((q, ξ), true)]
              (splitStrands J r p q f))) :
        𝟙_ C ⟶ endsObject F
          [((r', β), true), ((q', ξ), false), ((q, ξ), true), ((r, β), false)]) =
      η_ (J β) (J β)ᘁ ≫ (f ≫ StateSum.bendR' (Iso.refl _) g ▷ J ξ) ▷ (J β)ᘁ ⊗≫
        𝟙 (J β ⊗ ((J ξ)ᘁ ⊗ (J ξ ⊗ ((J β)ᘁ ⊗ 𝟙_ C)))) := by
    intro α f g
    rw [h₁ α g, h₂ α f]
    generalize StateSum.bendR' (Iso.refl (J ξ)ᘁ) g = u
    dsimp only [padEnds, endsObject, List.cons_append, List.nil_append, tensorListAppendIso_cons,
      tensorListAppendIso_nil, tensorList_cons, tensorList_nil, endObject, signedObject,
      cond_false, cond_true, F]
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
      whiskerLeftIso_inv]
    set X : 𝟙_ C ⟶ (J α ⊗ J ξ) ⊗ (J β)ᘁ := η_ (J β) (J β)ᘁ ≫ f ▷ (J β)ᘁ
    calc
      _ = η_ (J α) (J α)ᘁ ⊗≫ (u ▷ (J α)ᘁ ≫ (J β ⊗ (J ξ)ᘁ) ◁ (𝟙 (J α)ᘁ ⊗≫ (J α)ᘁ ◁ X ⊗≫
          ε_ (J α) (J α)ᘁ ▷ (J ξ ⊗ (J β)ᘁ))) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 (𝟙_ C) ⊗≫ (η_ (J α) (J α)ᘁ ▷ 𝟙_ C ≫ (J α ⊗ (J α)ᘁ) ◁ X) ⊗≫
          J α ◁ ε_ (J α) (J α)ᘁ ▷ (J ξ ⊗ (J β)ᘁ) ⊗≫ u ▷ (J ξ ⊗ (J β)ᘁ) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = 𝟙 (𝟙_ C) ⊗≫ X ⊗≫ (η_ (J α) (J α)ᘁ ▷ J α ⊗≫ J α ◁ ε_ (J α) (J α)ᘁ) ▷
          (J ξ ⊗ (J β)ᘁ) ⊗≫ u ▷ (J ξ ⊗ (J β)ᘁ) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = _ := by
        rw [ExactPairing.evaluation_coevaluation'']
        simp only [X]
        monoidal
  let L : (J β ⟶ (J β ⊗ (J ξ)ᘁ) ⊗ J ξ) →ₗ[k]
      (𝟙_ C ⟶ J β ⊗ ((J ξ)ᘁ ⊗ (J ξ ⊗ ((J β)ᘁ ⊗ 𝟙_ C)))) :=
    { toFun := fun x => η_ (J β) (J β)ᘁ ≫ x ▷ (J β)ᘁ ⊗≫ 𝟙 _
      map_add' := fun x y => by simp [monoidalComp]
      map_smul' := fun c x => by simp [monoidalComp] }
  calc
    _ = ∑ α, qdim k (J α) • ∑ i,
        L (b α i ≫ StateSum.bendR' (Iso.refl _) (StateSum.traceDual (b α) i) ▷ J ξ) :=
      Finset.sum_congr rfl fun α _ =>
        congrArg (_ • ·) (Finset.sum_congr rfl fun i _ => hsummand α _ _)
    _ = _ := by
      simp only [← map_sum, ← map_smul]
      rw [sum_qdim_smul_comp_bendR' J hJ β ξ b]
      exact h₀.symm

end Canon.StringNet
