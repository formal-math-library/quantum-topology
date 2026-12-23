/-
Twists, fusion with a box and the crossing of two boxes at the labels of level K.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Comparison.AlcoveBoxGraph
import Canon.Lemmas.Homfly.SUNSkein.VerlindeEquivalence
import Canon.Lemmas.QuantisationTheory.SkeinFunctor.Proofs.LevelCategory
import Canon.Lemmas.VerlindeSL.SkeinRelations

/-!
# The colours of the skein modular functor and alcove diagrams

Blanchet's category with direct sums is the Verlinde category of `SL_N`, where the object of an
alcove diagram has the twist of its label and its product with the box is the sum over the
diagrams with one cell more.

## Main results

* `FarTopology.ConformalBlocks.SkeinInputs.exists_levelFunctor`: the colours under the
  equivalence with the Verlinde category.
* `FarTopology.ConformalBlocks.SkeinInputs.twist_app_levelColour`: the twists.
* `FarTopology.ConformalBlocks.SkeinInputs.finrank_pants_word`: the words of pants with a box.
* `FarTopology.ConformalBlocks.SkeinInputs.braiding_box_comp_self`: the crossing of two boxes.
-/

open CategoryTheory MonoidalCategory KazhdanWenzl VerlindeSL YoungDiagram
open QuantisationTheory.SkeinFunctor (LevelCategory levelTwist levelColour levelFraming_spec
  isModular_levelTwist finrank_unit_levelColour_pair)
open TensorCat (tensorWord)

noncomputable section

namespace FarTopology.ConformalBlocks.SkeinInputs

variable {N K : ℕ} {hN : 2 ≤ N}

/-- There is one diagram with one cell. -/
theorem subsingleton_alc_one (n l : ℕ) : Subsingleton (Alc n l 1) := by
  refine ⟨fun μ ν => Alc.ext (YoungDiagram.ext ?_)⟩
  have h : ∀ (κ : Alc n l 1), κ.1.1.cells = {(0, 0)} := fun κ => by
    obtain ⟨c, hc⟩ := Finset.card_eq_one.1 (show κ.1.1.cells.card = 1 from κ.1.2.1)
    have h0 : ((0, 0) : ℕ × ℕ) ∈ κ.1.1.cells :=
      κ.1.1.isLowerSet (a := c) ⟨Nat.zero_le _, Nat.zero_le _⟩ (hc ▸ Finset.mem_singleton_self c)
    rw [hc] at h0 ⊢
    rw [Finset.mem_singleton.1 h0]
  rw [h, h]

/-- The content of the new cell of an edge, read in the row which grows. -/
theorem addedContent_eq_content {m k : ℕ} {μ : Alc N (N + K) m} {ν : Alc N (N + K) (m + 1)}
    (h : Alc.edge N (N + K) m μ ν)
    (hrow : ∀ i, ν.1.1.rowLen i = μ.1.1.rowLen i + if i = k then 1 else 0) :
    addedContent N μ ν = AlcoveBox.content μ.1.1 k := by
  have hins := cells_eq_insert_newCell (Alc.covBy_of_edge h)
  have hadd := isAddable_of_cells_eq_insert (newCell_notMem (Alc.covBy_of_edge h)) hins
  have hk : (newCell (Alc.covBy_of_edge h)).1 = k := by
    have h1 := rowLen_of_cells_eq_insert hadd hins k
    rw [hrow, if_pos rfl] at h1
    split_ifs at h1 with e
    · exact e.symm
    · omega
  rw [addedContent_eq h, AlcoveBox.content, hadd.snd_eq, hk]

/-- The parameters of level `K`: the powers of the framing and of the parameter cancel, and
the square of the parameter has order `N + K`. -/
theorem level_parameters (hN : 2 ≤ N) (hK : 1 ≤ K) :
    IsPrimitiveRoot (levelFraming N K : ℂ) (2 * N * (N + K)) ∧
      (levelFraming N K : ℂ) ^ N * (levelParameter N K : ℂ) = 1 ∧
      orderOf (levelParameter N K ^ 2) = N + K := by
  obtain ⟨hx, hs⟩ := levelFraming_spec hN K
  have hq : (levelParameter N K : ℂ) = ((levelFraming N K : ℂ) ^ N)⁻¹ := by
    rw [hs, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
  refine ⟨hx, ?_, orderOf_sq_of_isPrimitiveRoot (by omega) (by omega) hx hq⟩
  rw [hq, mul_inv_cancel₀ (pow_ne_zero _ (Units.ne_zero _))]

/-- **The twist of the object of a diagram** is the twist scalar of its label. -/
theorem twist_app_T (hN : 2 ≤ N) (hK : 1 ≤ K)
    (hc : (levelFraming N K : ℂ) ^ N * (levelParameter N K : ℂ) = 1)
    (P : PieriSystem ℂ (Ver.vectorObj (levelParameter N K) N) (Alc N (N + K))
      (Alc.edge N (N + K)))
    (hidem : ∀ m μ (p : PieriPath (Alc.edge N (N + K)) m μ),
      P.proj m μ p ≫ P.incl m μ p =
        Ver.wordEnd (levelParameter N K) N m (alcoveIdem (levelParameter N K) N (N + K) m μ p))
    (m : ℕ) (μ : Alc N (N + K) m) :
    (Ver.twist hc).hom.app (P.T m μ) = AlcoveBox.theta (alcLabel hN μ) • 𝟙 (P.T m μ) := by
  let _ := Ver.braided hc
  have hl := (level_parameters hN hK).2.2
  have hnl : N < N + K := by omega
  have : TensorCat.IsTensor ℂ (Ver (levelParameter N K) N).1 := Ver.isTensor _ N hN (by omega)
  induction m with
  | zero =>
    have h1 := (Ver.twist hc).hom.naturality P.unitIso.hom
    rw [Functor.id_map, (Ver.isTwist_twist hc).app_unit] at h1
    obtain rfl := P.root_unique μ
    have hθ : AlcoveBox.theta (alcLabel hN P.root) = 1 := by
      rw [alcLabel_root, AlcoveBox.theta, conformalWeight]
      simp [show (ModularFunctor.LabelSet.one : LevelLabel hN K).weight.1 = 0 from rfl]
    rw [hθ, one_smul]
    exact (cancel_mono P.unitIso.hom).1
      (h1.symm.trans ((Category.comp_id _).trans (Category.id_comp _).symm))
  | succ m ih =>
    obtain ⟨κ, hκ⟩ := Alc.exists_edge N (N + K) (by omega) m μ
    obtain ⟨k, -, hrow, he⟩ := AlcoveBox.exists_content (hN := hN) κ hκ
    have hd := Ver.doubleBraiding_comp_projR hN hl hnl hidem _
      (Ver.braiding_vectorObj hc (one_add_sq_ne_zero_of_orderOf hl (by omega))) hκ
    rw [addedContent_eq_content hκ hrow] at hd
    have hn := (Ver.twist hc).hom.naturality (P.projR κ μ)
    rw [Functor.id_map, (Ver.isTwist_twist hc) (P.T m κ) (Ver.vectorObj (levelParameter N K) N),
      ih, Ver.twist_app_vectorObj, MonoidalCategory.tensorHom_def] at hn
    simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      id_whiskerRight, whiskerLeft_id, Linear.smul_comp, Linear.comp_smul,
      Category.comp_id, smul_smul, Category.assoc, hd] at hn
    refine ((Category.id_comp _).symm.trans (congrArg (· ≫ (Ver.twist hc).hom.app (P.T (m + 1) μ))
      (P.inclR_projR κ μ hκ).symm)).trans ((Category.assoc _ _ _).trans
        ((congrArg (P.inclR κ μ ≫ ·) hn).trans ?_))
    rw [Linear.comp_smul, P.inclR_projR κ μ hκ]
    congr 1
    have hl' : ((K : ℝ) + N) ≠ 0 := by
      have : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
      positivity
    have hμ : (conformalWeight (alcLabel hN μ).weight : ℂ) =
        conformalWeight (alcLabel hN κ).weight + (2 * (AlcoveBox.content κ.1.1 k : ℂ) + N -
          (2 * m + 1) / N) / (2 * ((K : ℂ) + N)) := by
      rw [← sub_eq_iff_eq_add', eq_div_iff (by exact_mod_cast mul_ne_zero two_ne_zero hl')]
      have := congrArg (fun t : ℝ => (t : ℂ)) he
      push_cast at this
      linear_combination this
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hl0 : (N : ℂ) + K ≠ 0 := by exact_mod_cast (by omega : N + K ≠ 0)
    have hl1 : (K : ℂ) + N ≠ 0 := by rwa [add_comm]
    simp only [AlcoveBox.theta, hμ, levelFraming, levelParameter, Units.val_mk0,
      Units.val_inv_eq_inv_val, ← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_add,
      ← Complex.exp_int_mul]
    congr 1
    push_cast
    field_simp
    ring

/-- **The colours in the Verlinde category**: an equivalence which carries the colour of the
label of each alcove diagram to the object of the diagram. -/
theorem exists_levelFunctor (hN : 2 ≤ N) (hK : 1 ≤ K) :
    ∃ (hc : (levelFraming N K : ℂ) ^ N * (levelParameter N K : ℂ) = 1)
      (P : PieriSystem ℂ (Ver.vectorObj (levelParameter N K) N) (Alc N (N + K))
        (Alc.edge N (N + K))),
      letI := Ver.braided hc
      (∀ m μ (p : PieriPath (Alc.edge N (N + K)) m μ),
        P.proj m μ p ≫ P.incl m μ p =
          Ver.wordEnd (levelParameter N K) N m
            (alcoveIdem (levelParameter N K) N (N + K) m μ p)) ∧
      ∃ (F : LevelCategory N K ⥤ (Ver (levelParameter N K) N).1) (_ : F.Braided), F.Additive ∧
        F.Linear ℂ ∧ F.IsEquivalence ∧
        TensorCat.PreservesTwist F (levelTwist N K) (Ver.twist hc) ∧
        ∀ m (μ : Alc N (N + K) m), Nonempty (F.obj (levelColour (alcLabel hN μ)) ≅ P.T m μ) := by
  obtain ⟨hx, hc, hl⟩ := level_parameters hN hK
  have hnl : N < N + K := by omega
  obtain ⟨hrig⟩ := (Ver.isFusion (levelParameter N K) N hN (by omega)).rigid
  let _ : RightRigidCategory (Ver (levelParameter N K) N).1 := hrig.toRightRigidCategory
  obtain ⟨P, hP, hidem, F, hFb, hFa, hFl, hFe, hFt, hFy, -, -⟩ :=
    Homfly.SUNSkeinCategory.exists_verlindeEquivalence hN hK hx hc
  refine ⟨hc, P, hidem, F, hFb, hFa, hFl, hFe, hFt, fun m μ => ?_⟩
  obtain ⟨e⟩ := hFy _ (alcLabel hN μ).diagram_admissible
  obtain ⟨i⟩ := (Ver.nonempty_iso_iff_rowDiff_eq hN hl hnl hP hidem
    (μ' := μ) (μ := Alc.ofReduced (alcLabel hN μ).diagram
      (mem_reduced_of_admissible (alcLabel hN μ).diagram_admissible).1
      (mem_reduced_of_admissible (alcLabel hN μ).diagram_admissible).2)).2 (funext fun i => by
    show (alcLabel hN μ).diagram.rowLen i - (alcLabel hN μ).diagram.rowLen ((i : ℕ) + 1) =
      μ.1.1.rowLen i - μ.1.1.rowLen ((i : ℕ) + 1)
    rw [LevelLabel.diagram_rowLen, LevelLabel.diagram_rowLen,
      (alcLabel hN μ).rowLength_eq_weight_add i, alcLabel_weight]
    omega)
  exact ⟨e ≪≫ i⟩

/-- **The twist of the colour of a label** is its twist scalar. -/
theorem twist_app_levelColour (hK : 1 ≤ K) (a : LevelLabel hN K) :
    (levelTwist N K).hom.app (levelColour a) = AlcoveBox.theta a • 𝟙 (levelColour a) := by
  obtain ⟨m, μ, rfl⟩ := exists_alcLabel_eq hN a
  obtain ⟨hc, P, hidem, F, hFb, hFa, hFl, hFe, hFt, hF⟩ := exists_levelFunctor hN hK
  obtain ⟨e⟩ := hF m μ
  refine F.map_injective ?_
  have hn := (Ver.twist hc).hom.naturality e.hom
  rw [Functor.id_map, twist_app_T hN hK hc P hidem m μ, Linear.comp_smul] at hn
  erw [Functor.map_smul, F.map_id]
  rw [hFt, ← cancel_mono e.hom, Linear.smul_comp]
  exact hn.symm.trans (congrArg (AlcoveBox.theta (alcLabel hN μ) • ·)
    ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- The morphisms from the unit into a sum of objects are the families of morphisms into its
parts. -/
theorem finrank_hom_of_decomposition {C : Type*} [Category C] [Preadditive C] [Linear ℂ C]
    {ι : Type*} [Fintype ι] {A B : C} {T : ι → C} (i : ∀ j, T j ⟶ B) (p : ∀ j, B ⟶ T j)
    (hip : ∀ j, i j ≫ p j = 𝟙 (T j)) (hne : ∀ j j', j ≠ j' → i j ≫ p j' = 0)
    (hsum : ∑ j, p j ≫ i j = 𝟙 B) [∀ j, Module.Finite ℂ (A ⟶ T j)] :
    Module.finrank ℂ (A ⟶ B) = ∑ j, Module.finrank ℂ (A ⟶ T j) := by
  classical
  rw [← Module.finrank_pi_fintype ℂ]
  refine LinearEquiv.finrank_eq
    { toFun := fun v j => v ≫ p j
      map_add' := fun v w => funext fun j => Preadditive.add_comp _ _ _ _ _ _
      map_smul' := fun r v => funext fun j => Linear.smul_comp _ _ _ _ _ _
      invFun := fun f => ∑ j, f j ≫ i j
      left_inv := fun v => ?_
      right_inv := fun f => funext fun j => ?_ }
  · simp only [Category.assoc, ← Preadditive.comp_sum, hsum, Category.comp_id]
  · simp only [Preadditive.sum_comp, Category.assoc]
    rw [Finset.sum_eq_single j (fun j' _ h => by rw [hne j' j h, Limits.comp_zero])
      (fun h => absurd (Finset.mem_univ j) h), hip, Category.comp_id]

/-- The colour of the box is the colour of the diagram with one cell. -/
theorem exists_alc_one_eq (β : LevelLabel hN K) (hβ : β.weight.1 = boxShift N ⟨0, by omega⟩) :
    ∃ ν : Alc N (N + K) 1, alcLabel hN ν = β := by
  obtain ⟨ρ⟩ := nonempty_alc_zero (N := N) (K := K)
  obtain ⟨ν, -, hν⟩ := exists_edge_of_weight hN (μ := ρ) (c := β) (k := ⟨0, by omega⟩) (by
    rw [hβ, alcLabel_root]
    exact (zero_add _).symm)
  exact ⟨ν, hν⟩

/-- The object of the diagram with one cell is the vector object. -/
theorem nonempty_T_one_iso {q : ℂˣ} {n l : ℕ} (hn : n < l)
    (P : PieriSystem ℂ (Ver.vectorObj q n) (Alc n l) (Alc.edge n l)) (ν : Alc n l 1) :
    Nonempty (P.T 1 ν ≅ Ver.vectorObj q n) := by
  have := subsingleton_alc_one n l
  obtain ⟨ρ, hρ⟩ := Alc.exists_edge n l hn 0 ν
  have hs := P.sum_projR_inclR ρ
  rw [Fintype.sum_subsingleton _ ν] at hs
  exact ⟨⟨P.inclR ρ ν, P.projR ρ ν, P.inclR_projR ρ ν hρ, hs⟩ ≪≫
    whiskerRightIso (eqToIso (congrArg (P.T 0) (P.root_unique ρ)) ≪≫ P.unitIso) _ ≪≫ λ_ _⟩

/-- A crossing relation `x⁻¹ b - x b⁻¹ = z` is an equation of degree two of `b`. -/
theorem comp_self_of_crossing {C : Type*} [Category C] [Preadditive C] [Linear ℂ C] {A : C}
    (b : A ≅ A) (x z : ℂ) (hx : x ≠ 0) (h : x⁻¹ • b.hom - x • b.inv - z • 𝟙 A = 0) :
    b.hom ≫ b.hom = (x * z) • b.hom + x ^ 2 • 𝟙 A := by
  have h1 := congrArg (fun f => x • (b.hom ≫ f)) h
  simp only [Preadditive.comp_sub, Linear.comp_smul, Limits.comp_zero, smul_zero,
    Iso.hom_inv_id, Category.comp_id, smul_sub, smul_smul, mul_inv_cancel₀ hx, one_smul] at h1
  rw [sub_sub, sub_eq_zero] at h1
  rw [h1, sq, add_comm]

open Classical in
/-- **The words of pants with a box**: an invariant of the colours of `z`, the box and the label
of `μ` for each diagram with one cell more whose label is dual to `z`. -/
theorem finrank_pants_word (hK : 1 ≤ K) (β : LevelLabel hN K)
    (hβ : β.weight.1 = boxShift N ⟨0, by omega⟩) (z : LevelLabel hN K) {m : ℕ}
    (μ : Alc N (N + K) m) :
    Module.finrank ℂ (𝟙_ (LevelCategory N K) ⟶
        tensorWord [levelColour z, levelColour β, levelColour (alcLabel hN μ)]) =
      (Finset.univ.filter fun ν : Alc N (N + K) (m + 1) =>
        Alc.edge N (N + K) m μ ν ∧ z = ModularFunctor.LabelSet.dual (alcLabel hN ν)).card := by
  have hmod := isModular_levelTwist hN hK
  have := hmod.1.1
  have := TensorCat.IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := LevelCategory N K)
  have := TensorCat.IsMultitensor.monoidalLinear (k := ℂ) (C := LevelCategory N K)
  obtain ⟨hc, P, hidem, F, hFb, hFa, hFl, hFe, -, hF⟩ := exists_levelFunctor hN hK
  let _ := Ver.braided hc
  have : TensorCat.IsTensor ℂ (Ver (levelParameter N K) N).1 :=
    Ver.isTensor _ N hN (by have := (level_parameters hN hK).2.2; omega)
  obtain ⟨ν₁, rfl⟩ := exists_alc_one_eq β hβ
  obtain ⟨eb⟩ := hF 1 ν₁
  obtain ⟨eX⟩ := nonempty_T_one_iso (by omega) P ν₁
  obtain ⟨eμ⟩ := hF m μ
  let e := fun ν : Alc N (N + K) (m + 1) => (hF (m + 1) ν).some
  let j : (F.obj (levelColour (alcLabel hN ν₁) ⊗ levelColour (alcLabel hN μ))) ≅
      Ver.vectorObj (levelParameter N K) N ⊗ P.T m μ :=
    (Functor.Monoidal.μIso F _ _).symm ≪≫ ((eb ≪≫ eX) ⊗ᵢ eμ)
  let ι := {ν : Alc N (N + K) (m + 1) // Alc.edge N (N + K) m μ ν}
  let i : ∀ ν : ι, levelColour (alcLabel hN ν.1) ⟶
      levelColour (alcLabel hN ν₁) ⊗ levelColour (alcLabel hN μ) :=
    fun ν => F.preimage ((e ν.1).hom ≫ P.inclL μ ν.1 ≫ j.inv)
  let p : ∀ ν : ι, levelColour (alcLabel hN ν₁) ⊗ levelColour (alcLabel hN μ) ⟶
      levelColour (alcLabel hN ν.1) :=
    fun ν => F.preimage (j.hom ≫ P.projL μ ν.1 ≫ (e ν.1).inv)
  have hip : ∀ ν : ι, i ν ≫ p ν = 𝟙 _ := fun ν => F.map_injective (by
    simp [i, p, reassoc_of% P.inclL_projL μ ν.1 ν.2])
  have hne : ∀ ν ν' : ι, ν ≠ ν' → i ν ≫ p ν' = 0 := fun ν ν' h => F.map_injective (by
    have h0 : P.inclL μ ν.1 ≫ P.projL μ ν'.1 = 0 :=
      P.hom_eq_zero (fun e => h (Subtype.ext e)) _
    simp [i, p, reassoc_of% h0])
  have hsum : ∑ ν, p ν ≫ i ν = 𝟙 _ := F.map_injective (by
    have h1 : ∑ ν : ι, P.projL μ ν.1 ≫ P.inclL μ ν.1 = 𝟙 _ :=
      (Finset.sum_subtype (Finset.univ.filter fun ν => Alc.edge N (N + K) m μ ν) (by simp)
        fun ν => P.projL μ ν ≫ P.inclL μ ν).symm.trans ((Finset.sum_filter_of_ne fun ν _ h => by
          by_contra h'
          rw [P.projL_eq_zero μ ν h', Limits.zero_comp] at h
          exact h rfl).trans (P.sum_projL_inclL μ))
    rw [F.map_sum, F.map_id]
    simp only [Functor.map_comp, i, p, Functor.map_preimage, Category.assoc,
      Iso.inv_hom_id_assoc]
    rw [← Preadditive.comp_sum]
    simp only [← Category.assoc (P.projL μ _), ← Preadditive.sum_comp, h1, Category.id_comp,
      Iso.hom_inv_id])
  have hfin : ∀ X Y : LevelCategory N K, Module.Finite ℂ (X ⟶ Y) :=
    TensorCat.IsLocallyFinite.finite_hom
  refine ((Linear.homCongr ℂ (Iso.refl _) (whiskerLeftIso (levelColour z)
    (α_ (levelColour (alcLabel hN ν₁)) (levelColour (alcLabel hN μ)) (𝟙_ _)).symm)).finrank_eq.trans
      ((finrank_hom_of_decomposition
        (T := fun ν : ι => levelColour z ⊗ (levelColour (alcLabel hN ν.1) ⊗ 𝟙_ _))
        (fun ν => levelColour z ◁ i ν ▷ 𝟙_ _) (fun ν => levelColour z ◁ p ν ▷ 𝟙_ _)
        (fun ν => by simp only [← whiskerLeft_comp, ← comp_whiskerRight, hip, id_whiskerRight,
          whiskerLeft_id])
        (fun ν ν' h => by simp only [← whiskerLeft_comp, ← comp_whiskerRight, hne ν ν' h,
          MonoidalPreadditive.zero_whiskerRight, MonoidalPreadditive.whiskerLeft_zero])
        (by simp only [← whiskerLeft_comp, ← comp_whiskerRight, ← whiskerLeft_sum,
          ← sum_whiskerRight, hsum, id_whiskerRight, whiskerLeft_id])).trans
        (Finset.sum_congr rfl fun ν _ =>
          (finrank_unit_levelColour_pair hK z (alcLabel hN ν.1))))).trans ?_
  rw [Finset.sum_boole, Finset.card_filter, Finset.card_filter]
  simp only [Nat.cast_id]
  rw [← Finset.sum_subtype (Finset.univ.filter fun ν => Alc.edge N (N + K) m μ ν) (by simp)
    (fun ν => if z = ModularFunctor.LabelSet.dual (alcLabel hN ν) then 1 else 0), Finset.sum_filter]
  exact Finset.sum_congr rfl fun ν _ => by split_ifs <;> simp_all

/-- **The crossing of two boxes** satisfies an equation of degree two. -/
theorem braiding_box_comp_self (hK : 1 ≤ K) (β : LevelLabel hN K)
    (hβ : β.weight.1 = boxShift N ⟨0, by omega⟩) :
    (β_ (levelColour β) (levelColour β)).hom ≫ (β_ (levelColour β) (levelColour β)).hom =
      ((levelFraming N K : ℂ) * levelParameter N K +
          -(levelFraming N K : ℂ) / levelParameter N K) •
          (β_ (levelColour β) (levelColour β)).hom -
        ((levelFraming N K : ℂ) * levelParameter N K *
          (-(levelFraming N K : ℂ) / levelParameter N K)) •
          𝟙 (levelColour β ⊗ levelColour β) := by
  obtain ⟨hc, P, hidem, F, hFb, hFa, hFl, hFe, -, hF⟩ := exists_levelFunctor hN hK
  let _ := Ver.braided hc
  obtain ⟨ν₁, rfl⟩ := exists_alc_one_eq β hβ
  obtain ⟨eb⟩ := hF 1 ν₁
  obtain ⟨eX⟩ := nonempty_T_one_iso (by omega) P ν₁
  set X := Ver.vectorObj (levelParameter N K) N
  let j : F.obj (levelColour (alcLabel hN ν₁) ⊗ levelColour (alcLabel hN ν₁)) ≅ X ⊗ X :=
    (Functor.Monoidal.μIso F _ _).symm ≪≫ ((eb ≪≫ eX) ⊗ᵢ (eb ≪≫ eX))
  have hj : F.map (β_ (levelColour (alcLabel hN ν₁)) (levelColour (alcLabel hN ν₁))).hom =
      j.hom ≫ (β_ X X).hom ≫ j.inv := by
    simp only [j, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.trans_inv, Iso.symm_inv,
      tensorIso_inv, Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv, Category.assoc,
      ← BraidedCategory.braiding_naturality_assoc]
    simp [Functor.map_braiding]
  have hsq := comp_self_of_crossing (β_ X X) _ _ (Units.ne_zero (levelFraming N K))
    ((congrArg (fun c : ℂ => c • (β_ X X).hom - _ - _)
      (Units.val_inv_eq_inv_val (levelFraming N K)).symm).trans (Ver.crossing_vectorObj hc))
  have hx : (levelFraming N K : ℂ) ≠ 0 := Units.ne_zero _
  have hs : (levelParameter N K : ℂ) ≠ 0 := Units.ne_zero _
  refine F.map_injective ?_
  rw [Functor.map_comp, Functor.map_sub, Functor.map_smul, Functor.map_smul, F.map_id, hj]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% hsq]
  simp only [Preadditive.add_comp, Linear.smul_comp, Preadditive.comp_add, Linear.comp_smul,
    Category.id_comp, Iso.hom_inv_id, Units.val_inv_eq_inv_val]
  match_scalars <;> field_simp
  ring

end FarTopology.ConformalBlocks.SkeinInputs

end
