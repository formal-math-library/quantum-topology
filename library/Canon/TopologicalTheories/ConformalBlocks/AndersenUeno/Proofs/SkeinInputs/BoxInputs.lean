/-
The inputs of the comparison on spheres of boxes for a skein modular functor.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Readout.Moves
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.SkeinInputs.Colours
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.BoxInputs
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.TwistRelations
import Canon.Lemmas.QuantisationTheory.SkeinFunctor.Proofs.LevelAnomaly

/-!
# Inputs of the comparison on spheres of boxes for a skein modular functor

In the readings of the standard spheres the full turn at a point is the twist of its colour and
the half turn of two boxes their crossing.  So for the graph of alcove diagrams a skein modular
functor has the inputs of the comparison, with the scalars of a vacua modular functor.

## Main results

* `FarTopology.ConformalBlocks.SkeinInputs.map_pointTurnHom_zero`: the twists.
* `FarTopology.ConformalBlocks.SkeinInputs.hasBoxPaths`: the dimensions.
* `FarTopology.ConformalBlocks.SkeinInputs.hasBoxInputs`: the inputs.
-/

open BordismB BordismB.MarkedSurface CategoryTheory MonoidalCategory KazhdanWenzl
open QuantisationTheory.SkeinFunctor (LevelCategory levelColour isModular_levelTwist
  sq_positiveRoot_levelTwist finrank_unit_levelColour zpow_neg_anomaly_levelTwist)
open TensorCat (tensorWord braidAt twistAt)
open scoped Topology

noncomputable section

namespace FarTopology.ConformalBlocks.SkeinInputs

universe v u

/-- A twist which is a scalar on a letter is that scalar on the word. -/
theorem twistAt_eq_smul {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] {θ : 𝟭 C ≅ 𝟭 C} {X : C}
    {t : ℂ} (h : θ.hom.app X = t • 𝟙 X) (B : List C) :
    ∀ A : List C, twistAt θ A X B = t • 𝟙 (tensorWord (A ++ X :: B))
  | [] => by
    show θ.hom.app X ▷ tensorWord B = _
    rw [h, MonoidalLinear.smul_whiskerRight]
    erw [id_whiskerRight]
    rfl
  | U :: A => by
    show U ◁ twistAt θ A X B = _
    rw [twistAt_eq_smul h B A, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id]
    rfl

/-- A word split at one of its places. -/
theorem exists_split_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (p : Fin n) :
    ∃ A B, List.ofFn f = A ++ f p :: B ∧ A.length = (p : ℕ) := by
  refine ⟨(List.ofFn f).take p, (List.ofFn f).drop (p + 1), ?_, by simp⟩
  conv_lhs => rw [← List.take_append_drop (p : ℕ) (List.ofFn f)]
  rw [List.drop_eq_getElem_cons (by simp), List.getElem_ofFn]

/-- An equation of degree two of the braiding is one of the braiding of the first letters of a
word. -/
theorem braidAt_nil_comp_self {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] {X : C}
    {r p : ℂ} (h : (β_ X X).hom ≫ (β_ X X).hom = r • (β_ X X).hom - p • 𝟙 (X ⊗ X)) (B : List C) :
    braidAt [] X X B ≫ braidAt [] X X B =
      r • braidAt [] X X B - p • 𝟙 (tensorWord ([] ++ X :: X :: B)) := by
  show ((α_ X X (tensorWord B)).inv ≫ (β_ X X).hom ▷ tensorWord B ≫
      (α_ X X (tensorWord B)).hom) ≫ ((α_ X X (tensorWord B)).inv ≫
      (β_ X X).hom ▷ tensorWord B ≫ (α_ X X (tensorWord B)).hom) =
    r • ((α_ X X (tensorWord B)).inv ≫ (β_ X X).hom ▷ tensorWord B ≫
      (α_ X X (tensorWord B)).hom) - p • 𝟙 (X ⊗ X ⊗ tensorWord B)
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, h, ← Linear.comp_smul, ← Linear.smul_comp,
    ← MonoidalLinear.smul_whiskerRight, sub_eq_add_neg, sub_eq_add_neg,
    MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add, ← neg_smul,
    ← neg_smul, MonoidalLinear.smul_whiskerRight (-p), id_whiskerRight, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, Iso.inv_hom_id]

/-- A map read as a composite with an endomorphism has its equation of degree two. -/
theorem map_map_eq_of_reading {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    {M : Type*} [AddCommGroup M] [Module ℂ M] {A Z Z' : C} (R : M ≃ₗ[ℂ] (A ⟶ Z)) (g : Z = Z')
    (b : Z' ⟶ Z') {r p : ℂ} (hb : b ≫ b = r • b - p • 𝟙 Z') (f : M → M)
    (hf : ∀ u, R (f u) = R u ≫ eqToHom g ≫ b ≫ eqToHom g.symm) (u : M) :
    f (f u) = r • f u - p • u := by
  subst g
  refine R.injective ?_
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hf
  rw [map_sub, map_smul, map_smul, hf, hf, Category.assoc, hb, Preadditive.comp_sub,
    Linear.comp_smul, Linear.comp_smul, Category.comp_id]

/-- Morphisms of standard spheres given by equal diffeomorphisms are equal. -/
theorem standardHom_of_eq {Λ : Type} {n : ℕ}
    {φ ψ : Morphism.MarkedDiffeo (standardSphere n) (standardSphere n)} (e : φ = ψ)
    {σ τ : _root_.Equiv.Perm (Fin n)} (hσ : ∀ j, φ.1 (standardPoint n j) = standardPoint n (σ j))
    (hτ : ∀ j, ψ.1 (standardPoint n j) = standardPoint n (τ j)) {l l' : Fin n → Λ}
    (h : ∀ j, l' (σ j) = l j) (h' : ∀ j, l' (τ j) = l j) (s : ℤ) :
    standardHom φ σ hσ h s = standardHom ψ τ hτ h' s :=
  Labeled.Hom.ext (Morphism.ext (congrArg (Quot.mk _) e) rfl)

variable {Λ : Type} [ModularFunctor.LabelSet Λ] [Finite Λ] (V : BordismB.ModularFunctor Λ)

/-- A morphism of labelled spheres acts injectively. -/
theorem map_injective {X Y : Labeled Λ} (f : X ⟶ Y) : Function.Injective (V.map f) := by
  have := isIso_labeledHom f
  intro v w h
  have key : ∀ u, V.map (inv f) (V.map f u) = u := fun u =>
    ((map_comp_apply V f (inv f) u).symm.trans (congrArg (fun g => V.map g u) (IsIso.hom_inv_id f)))
      |>.trans (by simp)
  rw [← key v, h, key]

/-- The turn by no turns acts as the identity. -/
theorem map_pointTurnHom_none {n : ℕ} [NeZero n] (l : Fin n → Λ) (j : Fin n)
    (v : V.obj (standardLabeled l)) : V.map (pointTurnHom l j 0 0) v = v := by
  have h : pointTurnHom l j 0 0 = 𝟙 (standardLabeled l) :=
    Labeled.Hom.ext (Morphism.ext (congrArg (Quot.mk _) (pointTurn_zero j)) rfl)
  rw [h]
  simp

/-- Turns at one point act by composition. -/
theorem map_pointTurnHom_add {n : ℕ} [NeZero n] (l : Fin n → Λ) (j : Fin n) (a b : ℤ)
    (v : V.obj (standardLabeled l)) :
    V.map (pointTurnHom l j b 0) (V.map (pointTurnHom l j a 0) v) =
      V.map (pointTurnHom l j (a + b) 0) v := by
  refine (map_map_standardHom _ _ _ _ v).trans (congrArg (fun g => V.map g v) ?_)
  exact standardHom_of_eq (pointTurn_trans_pointTurn j a b) _ _ _ _ 0

/-- An equation of degree two of a morphism holds for its conjugates. -/
theorem map_map_eq_of_conj {X X' : Labeled Λ} (S : X ⟶ X') (f : X ⟶ X) (f' : X' ⟶ X')
    (e : f ≫ S = S ≫ f') {r p : ℂ}
    (h : ∀ u, V.map f' (V.map f' u) = r • V.map f' u - p • u) (v : V.obj X) :
    V.map f (V.map f v) = r • V.map f v - p • v := by
  have hc : ∀ u, V.map f' (V.map S u) = V.map S (V.map f u) := fun u =>
    ((map_comp_apply V S f' u).symm.trans (congrArg (fun g => V.map g u) e.symm)).trans
      (map_comp_apply V f S u)
  refine map_injective V S ?_
  rw [map_sub, map_smul, map_smul, ← hc, ← hc]
  exact h _

omit [ModularFunctor.LabelSet Λ] [Finite Λ] in
/-- The rotation carries the half turn at a point to that at the next. -/
theorem halfTurnHom_comp_rigidStepHom {n : ℕ} [NeZero n] (hn : 2 ≤ n) {l l' m m' : Fin n → Λ}
    (hstep : ∀ j, l' (j + 1) = l j) (hstep' : ∀ j, m' (j + 1) = m j) (j k : Fin n) (hk : j + 1 = k)
    (hl : ∀ a, m (_root_.Equiv.swap j (j + 1) a) = l a)
    (hl' : ∀ a, m' (_root_.Equiv.swap k (k + 1) a) = l' a) :
    standardHom (halfTurn n hn j) _ (halfTurn_apply n hn j) hl 0 ≫ rigidStepHom hstep' 0 =
      rigidStepHom hstep 0 ≫ standardHom (halfTurn n hn k) _ (halfTurn_apply n hn k) hl' 0 := by
  subst hk
  exact (standardHom_comp _ _ _ _ _ _ _ _ _ _).trans
    ((standardHom_of_eq (halfTurn_trans_rigidStep hn j) _ _ _ _ _).trans
      (standardHom_comp _ _ _ _ _ _ _ _ _ _).symm)

/-- **One turn at the only point** of a sphere is isotopic to none. -/
theorem isotopic_pointTurn_one :
    Morphism.Isotopic (pointTurn 1 0 0) (pointTurn 1 (0 : Fin 1) 1) := by
  have hπ := Real.pi_pos
  set A : ℝ := Real.pi / (4 * (1 : ℕ))
  set B : ℝ := Real.pi / (2 * (1 : ℕ))
  have hAB : Real.cos B < Real.cos A := cos_pointRadius 1
  have hA : Real.cos A < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by simp only [A]; push_cast; linarith)
      (by simp only [A]; positivity)
  have hnear : ∀ᶠ t in 𝓝 (-1 : ℝ),
      2 * Real.pi - capAngle A B (2 * Real.pi) (-t) = (fun _ : ℝ => (0 : ℝ)) t ∧
        Real.cos ((fun _ : ℝ => (0 : ℝ)) t) = 1 := by
    filter_upwards [ge_mem_nhds (show (-1 : ℝ) < -Real.cos A by linarith)] with t ht
    simp [capAngle_of_le hAB (le_neg_of_le_neg ht)]
  refine isotopic_of_turns (standardAngle 1 0 - Real.pi) (θ₀ := fun _ => 0) contDiff_const
    (contDiff_const.sub ((contDiff_capAngle A B (2 * Real.pi)).comp contDiff_neg)) hnear
    (fun l => ?_) (fun x => ?_) (fun x => ?_)
  · rw [Subsingleton.elim l 0, sub_sub_cancel_left, Real.cos_neg, Real.cos_pi]
    exact hnear
  · rw [pointTurn_zero]
    exact (Surface.equatorTurn_of_cos_eq_one (by simp)).symm
  · exact pointTurn_one_val 1 0 (by rw [sub_add_cancel]) x

section Level

variable {N K : ℕ} {hN : 2 ≤ N} {W : BordismB.ModularFunctor (LevelLabel hN K)}

/-- **The readings at level `K`**: a turn at a point after the first is the twist scalar of its
label, the half turn of two boxes their crossing. -/
theorem exists_level_readouts (hK : 1 ≤ K) (hV : IsSkeinModularFunctor hN K W) (m : ℕ) :
    ∃ R : ∀ l : Fin (m + 1) → LevelLabel hN K, W.obj (standardLabeled l) ≃ₗ[ℂ]
        (𝟙_ (LevelCategory N K) ⟶
          tensorWord (List.ofFn fun k : Fin (m + 1) => levelColour (l k.rev))),
      (∀ (l : Fin (m + 1) → LevelLabel hN K) (j : Fin m) (v : W.obj (standardLabeled l)),
        W.map (pointTurnHom l j.succ 1 0) v = AlcoveBox.theta (l j.succ) • v) ∧
      ∀ (hn : 2 ≤ m + 1) (l l' : Fin (m + 1) → LevelLabel hN K) (i : Fin (m - 1))
        (A : List (LevelCategory N K)) (X Y : LevelCategory N K) (B : List (LevelCategory N K))
        (hl : ∀ a, l' (_root_.Equiv.swap (leftMark i).succ ((leftMark i).succ + 1) a) = l a)
        (hs : (List.ofFn fun k : Fin (m + 1) => levelColour (l k.rev)) = A ++ X :: Y :: B)
        (ht : A ++ Y :: X :: B = List.ofFn fun k : Fin (m + 1) => levelColour (l' k.rev))
        (_ : A.length = m - 2 - (i : ℕ)) (v : W.obj (standardLabeled l)),
        R l' (W.map (standardHom (halfTurn (m + 1) hn (leftMark i).succ) _
            (halfTurn_apply (m + 1) hn (leftMark i).succ) hl 0) v) =
          R l v ≫ eqToHom (congrArg tensorWord hs) ≫ braidAt A X Y B ≫
            eqToHom (congrArg tensorWord ht) := by
  have hmod := isModular_levelTwist hN hK
  have := hmod.1.1
  have := TensorCat.IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := LevelCategory N K)
  have := TensorCat.IsMultitensor.monoidalLinear (k := ℂ) (C := LevelCategory N K)
  obtain ⟨R, hturn, hhalf⟩ :=
    Skein.exists_readouts hmod (sq_positiveRoot_levelTwist hN hK).2 hV m
  refine ⟨R, fun l j v => (R l).injective ?_, hhalf⟩
  have hp : m - 1 - (j : ℕ) < m + 1 := by omega
  have hrev : (⟨m - 1 - (j : ℕ), hp⟩ : Fin (m + 1)).rev = j.succ := Fin.ext (by
    have := j.isLt
    simp only [Fin.val_rev, Fin.val_succ]
    omega)
  obtain ⟨A, B, hs, hlen⟩ := exists_split_ofFn
    (fun k : Fin (m + 1) => levelColour (l k.rev)) ⟨m - 1 - (j : ℕ), hp⟩
  rw [hturn l j A _ B hs hlen v, twistAt_eq_smul (twist_app_levelColour hK _) B A, map_smul]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, eqToHom_trans, eqToHom_refl,
    Category.comp_id]
  rw [hrev]

/-- The dimension of the space of a standard sphere is that of the word of its colours. -/
theorem finrank_obj_standardLabeled (hK : 1 ≤ K) (hV : IsSkeinModularFunctor hN K W) {m : ℕ}
    (l : Fin (m + 1) → LevelLabel hN K) :
    Module.finrank ℂ (W.obj (standardLabeled l)) = Module.finrank ℂ
      (𝟙_ (LevelCategory N K) ⟶
        tensorWord (List.ofFn fun k : Fin (m + 1) => levelColour (l k.rev))) := by
  obtain ⟨R, -, -⟩ := exists_level_readouts hK hV m
  exact (R l).finrank_eq

open Classical in
/-- The space of the sphere with one point. -/
theorem finrank_obj_single (hK : 1 ≤ K) (hV : IsSkeinModularFunctor hN K W)
    (l : Fin 1 → LevelLabel hN K) :
    Module.finrank ℂ (W.obj (standardLabeled l)) =
      if l 0 = ModularFunctor.LabelSet.one then 1 else 0 := by
  rw [finrank_obj_standardLabeled hK hV l,
    show (List.ofFn fun k : Fin 1 => levelColour (l k.rev)) = [levelColour (l 0)] by simp]
  exact finrank_unit_levelColour hK (l 0)

/-- **One turn at a point** acts by the twist scalar of the label. -/
theorem map_pointTurnHom_one (hK : 1 ≤ K) (hV : IsSkeinModularFunctor hN K W) {n : ℕ} [NeZero n]
    (l : Fin n → LevelLabel hN K) (j : Fin n) (v : W.obj (standardLabeled l)) :
    W.map (pointTurnHom l j 1 0) v = AlcoveBox.theta (l j) • v := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := NeZero.ne n; omega⟩
  induction j using Fin.cases with
  | succ j =>
    obtain ⟨R, h, -⟩ := exists_level_readouts hK hV m
    exact h l j v
  | zero =>
    cases m with
    | zero =>
      have h : pointTurnHom l 0 1 0 = pointTurnHom l 0 0 0 :=
        (standardHom_congr isotopic_pointTurn_one _ _ _ _ 0).symm
      rw [h, map_pointTurnHom_none]
      have hd := finrank_obj_single hK hV l
      by_cases h0 : l 0 = ModularFunctor.LabelSet.one
      · have hθ : AlcoveBox.theta (l 0) = 1 := by
          rw [h0, AlcoveBox.theta, conformalWeight]
          simp [show (ModularFunctor.LabelSet.one : LevelLabel hN K).weight.1 = 0 from rfl]
        rw [hθ, one_smul]
      · rw [if_neg h0] at hd
        have : Subsingleton (W.obj (standardLabeled l)) := Module.finrank_zero_iff.1 hd
        exact Subsingleton.elim _ _
    | succ m =>
      let l' : Fin (m + 2) → LevelLabel hN K := fun i => l (i - 1)
      have hl : ∀ i, l' (i + 1) = l i := fun i => congrArg l (add_sub_cancel_right i 1)
      obtain ⟨R, h, -⟩ := exists_level_readouts hK hV (m + 1)
      have h1 := h l' 0 (W.map (rigidStepHom hl 0) v)
      rw [show (Fin.succ (0 : Fin (m + 1))) = (0 : Fin (m + 2)) + 1 by simp, hl 0] at h1
      refine map_injective W (rigidStepHom hl 0) ?_
      rw [map_smul, ← h1]
      refine ((map_map_standardHom _ _ _ _ v).trans ?_).trans
        (map_map_standardHom _ _ _ _ v).symm
      exact congrArg (fun g => W.map g v)
        (standardHom_of_eq (pointTurn_trans_rigidStep (0 : Fin (m + 2)) 1) _ _ _ _ 0)

/-- **The twists at points**: full turns act by powers of the twist scalar of the label. -/
theorem map_pointTurnHom_zero (hK : 1 ≤ K) (hV : IsSkeinModularFunctor hN K W) {n : ℕ} [NeZero n]
    (l : Fin n → LevelLabel hN K) (j : Fin n) (k : ℤ) (v : W.obj (standardLabeled l)) :
    W.map (pointTurnHom l j k 0) v = AlcoveBox.theta (l j) ^ k • v := by
  induction k using Int.induction_on with
  | zero => rw [map_pointTurnHom_none, zpow_zero, one_smul]
  | succ k ih =>
    rw [← map_pointTurnHom_add, ih, map_smul, map_pointTurnHom_one hK hV, smul_smul,
      zpow_add_one₀ (AlcoveBox.theta_ne_zero _)]
  | pred k ih =>
    rw [show (-(k : ℤ)) = (-(k : ℤ) - 1) + 1 by ring, ← map_pointTurnHom_add,
      map_pointTurnHom_one hK hV, zpow_add_one₀ (AlcoveBox.theta_ne_zero _),
      mul_comm, ← smul_smul] at ih
    exact smul_right_injective _ (AlcoveBox.theta_ne_zero (l j)) ih

/-- **The paths of boxes of alcove diagrams.** -/
theorem hasBoxPaths (hK : 1 ≤ K) (hV : IsSkeinModularFunctor hN K W) (β : LevelLabel hN K)
    (hβ : β.weight.1 = boxShift N ⟨0, by omega⟩) :
    HasBoxPaths β (Alc.edge N (N + K))
      (fun _ μ => ModularFunctor.LabelSet.dual (alcLabel hN μ)) W := by
  classical
  have hdual : Function.Injective (ModularFunctor.LabelSet.dual : LevelLabel hN K → _) :=
    Function.LeftInverse.injective ModularFunctor.LabelSet.dual_dual
  have hone : ∀ ρ : Alc N (N + K) 0, ModularFunctor.LabelSet.dual (alcLabel hN ρ) =
      (ModularFunctor.LabelSet.one : LevelLabel hN K) := fun ρ => by
    rw [alcLabel_root, ModularFunctor.LabelSet.dual_one]
  have hcomb : ∀ x, Module.finrank ℂ (W.obj (boxComb β 0 x)) =
      if x = ModularFunctor.LabelSet.one then 1 else 0 := fun x => by
    rw [boxComb, finrank_obj_single hK hV, show (0 : Fin 1) = Fin.last 0 from rfl, combLabel_last]
  have hpants : ∀ m (μ : Alc N (N + K) m) z,
      Module.finrank ℂ (W.obj (boxPants β
        (ModularFunctor.LabelSet.dual (ModularFunctor.LabelSet.dual (alcLabel hN μ))) z)) =
      (Finset.univ.filter fun ν : Alc N (N + K) (m + 1) => Alc.edge N (N + K) m μ ν ∧
        z = ModularFunctor.LabelSet.dual (alcLabel hN ν)).card := fun m μ z => by
    rw [boxPants, finrank_obj_standardLabeled hK hV, ModularFunctor.LabelSet.dual_dual,
      ← finrank_pants_word hK β hβ z μ]
    congr 3
  obtain ⟨ρ₀⟩ := nonempty_alc_zero (N := N) (K := K)
  refine
    { injective := fun m => hdual.comp (alcLabel_injective hN m)
      pred := fun m ν => Alc.exists_edge N (N + K) (by omega) m ν
      root_ne := fun x hx => Module.finrank_zero_iff.1 ((hcomb x).trans
        (if_neg fun h => hx ρ₀ (h.trans (hone ρ₀).symm)))
      root := fun ρ => (hcomb _).trans (if_pos (hone ρ))
      pants_ne := fun m μ z hz => Module.finrank_zero_iff.1 ((hpants m μ z).trans ?_)
      pants := fun m μ ν h => (hpants m μ _).trans ?_ }
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun ν _ h => hz ν h.1 h.2
  · refine Finset.card_eq_one.2 ⟨ν, Finset.eq_singleton_iff_unique_mem.2
      ⟨by simp [h], fun ν' h' => ?_⟩⟩
    exact (alcLabel_injective hN _ (hdual (Finset.mem_filter.1 h').2.2)).symm

/-- **The half turn of two boxes in three points** satisfies the equation of degree two. -/
theorem map_halfTurn_quadratic (hK : 1 ≤ K) (hV : IsSkeinModularFunctor hN K W)
    (β : LevelLabel hN K) (hβ : β.weight.1 = boxShift N ⟨0, by omega⟩) (x : LevelLabel hN K)
    (v : W.obj (standardLabeled ![β, β, x])) :
    W.map (standardHom (halfTurn 3 (by omega) 0) _ (halfTurn_apply 3 (by omega) 0)
        (pairLabel_swap ![β, β, x] rfl) 0)
      (W.map (standardHom (halfTurn 3 (by omega) 0) _ (halfTurn_apply 3 (by omega) 0)
        (pairLabel_swap ![β, β, x] rfl) 0) v) =
      ((levelFraming N K : ℂ) * levelParameter N K +
          -(levelFraming N K : ℂ) / levelParameter N K) •
        W.map (standardHom (halfTurn 3 (by omega) 0) _ (halfTurn_apply 3 (by omega) 0)
          (pairLabel_swap ![β, β, x] rfl) 0) v -
      ((levelFraming N K : ℂ) * levelParameter N K *
        (-(levelFraming N K : ℂ) / levelParameter N K)) • v := by
  have hmod := isModular_levelTwist hN hK
  have := hmod.1.1
  have := TensorCat.IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := LevelCategory N K)
  have := TensorCat.IsMultitensor.monoidalLinear (k := ℂ) (C := LevelCategory N K)
  obtain ⟨R, -, hhalf⟩ := exists_level_readouts hK hV 2
  let l : Fin 3 → LevelLabel hN K := ![x, β, β]
  have hstep : ∀ j : Fin 3, l (j + 1) = ![β, β, x] j := fun j => by fin_cases j <;> rfl
  have hswap : ∀ a, l (_root_.Equiv.swap (leftMark (0 : Fin 1)).succ
      ((leftMark (0 : Fin 1)).succ + 1) a) = l a := fun a => by
    fin_cases a <;> rfl
  have hw : (List.ofFn fun k : Fin 3 => levelColour (l k.rev)) =
      [] ++ levelColour β :: levelColour β :: [levelColour x] := by simp [l, Fin.rev]
  refine map_map_eq_of_conj W (rigidStepHom hstep 0) _ _
    (halfTurnHom_comp_rigidStepHom (n := 2 + 1) (by omega) hstep hstep 0
      (leftMark (0 : Fin (2 - 1))).succ (by decide) _ hswap) (fun u => ?_) v
  exact map_map_eq_of_reading (R l) (congrArg tensorWord hw) _
    (braidAt_nil_comp_self (braiding_box_comp_self hK β hβ) [levelColour x]) _
    (fun u => hhalf _ l l 0 [] _ _ _ hswap hw hw.symm rfl u) u

/-- **The inputs of the comparison on spheres of boxes** for a skein modular functor. -/
theorem hasBoxInputs (hK : 1 ≤ K) (hV : IsSkeinModularFunctor hN K W) (β : LevelLabel hN K)
    (hβ : β.weight.1 = boxShift N ⟨0, by omega⟩) :
    HasBoxInputs β (Alc.edge N (N + K))
      (fun _ μ => ModularFunctor.LabelSet.dual (alcLabel hN μ))
      (fun μ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * conformalWeight μ.weight))
      ((levelFraming N K : ℂ) * levelParameter N K)
      (-(levelFraming N K : ℂ) / levelParameter N K)
      (Complex.exp (-((Real.pi : ℂ) * Complex.I * centralCharge N K) / 4)) W where
  paths := hasBoxPaths hK hV β hβ
  turn _ _ l j k v := map_pointTurnHom_zero hK hV l j k v
  quadratic := map_halfTurn_quadratic hK hV β hβ
  weight X f hf v := by
    rw [Skein.map_eq_zpow_smul_of_class_id (isModular_levelTwist hN hK)
      (sq_positiveRoot_levelTwist hN hK).2 hV f hf v,
      zpow_neg_anomaly_levelTwist hN hK, frameFactor, ← Complex.exp_int_mul]
    congr 2
    ring

end Level

end FarTopology.ConformalBlocks.SkeinInputs

end
