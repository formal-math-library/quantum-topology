import Canon.Other.Proofs.Lemmas.Category.PartialTrace
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.KirbyColour
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Semisimple

/-!
# The blow-up identity

The encircling of a strand by a curled circle is natural in the strand. As the degrees outside the
integers are semisimple, a strand coloured by any module of such a degree, curled and encircled by
a Kirby colour of that degree and framing `±1`, is `Δ±` times the identity.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits Finset

namespace Canon

/-- A closed-up family that commutes with `f` gives partial traces that commute with `f`. -/
lemma rightPartialTrace_comp_eq_comp {C : Type*} [Category C] [MonoidalCategory C]
    [RightRigidCategory C] [PivotalCategory C] {U W W' : C} (f : W ⟶ W') {F : W ⊗ U ⟶ W ⊗ U}
    {F' : W' ⊗ U ⟶ W' ⊗ U} (h : F ≫ f ▷ U = f ▷ U ≫ F') :
    rightPartialTrace U F ≫ f = f ≫ rightPartialTrace U F' := by
  have h1 := rightPartialTrace_naturality (𝟙 W) F f
  have h2 := rightPartialTrace_naturality f F' (𝟙 W')
  simp only [id_whiskerRight, Category.id_comp, Category.comp_id] at h1 h2
  rw [← h1, h, h2]

/-- The double braidings and a morphism on the closed factor commute with a morphism on the open
factor. -/
lemma doubleBraiding_comp_whiskerRight {C : Type*} [Category C] [MonoidalCategory C]
    [BraidedCategory C] {U W W' : C} (f : W ⟶ W') (u : U ⟶ U) :
    ((β_ W U).hom ≫ (β_ U W).hom ≫ W ◁ u) ≫ f ▷ U =
        f ▷ U ≫ (β_ W' U).hom ≫ (β_ U W').hom ≫ W' ◁ u ∧
      ((β_ U W).inv ≫ (β_ W U).inv ≫ W ◁ u) ≫ f ▷ U =
        f ▷ U ≫ (β_ U W').inv ≫ (β_ W' U).inv ≫ W' ◁ u := by
  constructor <;>
    simp only [Category.assoc, whisker_exchange, BraidedCategory.braiding_naturality_left_assoc,
      BraidedCategory.braiding_naturality_right_assoc,
      BraidedCategory.braiding_inv_naturality_left_assoc,
      BraidedCategory.braiding_inv_naturality_right_assoc]

namespace UnrolledWeightModule

open UnrolledQuantumGroup

variable {r : ℕ} [r.AtLeastTwo]

/-- The positive encircling is natural in the strand. -/
lemma encircledPlusBy_naturality (U : UnrolledWeightModule r) {W W' : UnrolledWeightModule r}
    (f : W ⟶ W') : encircledPlusBy U W ≫ f = f ≫ encircledPlusBy U W' := by
  rw [encircledPlusBy, encircledPlusBy, Category.assoc,
    rightPartialTrace_comp_eq_comp f (doubleBraiding_comp_whiskerRight f _).2, ← Category.assoc,
    ← RibbonCategory.twist_naturality f, Category.assoc]

/-- The negative encircling is natural in the strand. -/
lemma encircledMinusBy_naturality (U : UnrolledWeightModule r) {W W' : UnrolledWeightModule r}
    (f : W ⟶ W') : encircledMinusBy U W ≫ f = f ≫ encircledMinusBy U W' := by
  have hf : (RibbonCategory.twist W).inv ≫ f = f ≫ (RibbonCategory.twist W').inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← RibbonCategory.twist_naturality f, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  rw [encircledMinusBy, encircledMinusBy, Category.assoc,
    rightPartialTrace_comp_eq_comp f (doubleBraiding_comp_whiskerRight f _).1, ← Category.assoc,
    hf, Category.assoc]

/-- A natural endomorphism that is the scalar `c` on the modules `V_a` of a degree without
integers is `c` on every module of that degree. -/
lemma eq_smul_id_of_natural {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hg : g ∉ Set.range fun n : ℤ =>
      (QuotientAddGroup.mk (n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    (φ : ∀ W : UnrolledWeightModule r, W ⟶ W)
    (nat : ∀ {W W' : UnrolledWeightModule r} (f : W ⟶ W'), φ W ≫ f = f ≫ φ W') {c : ℂ}
    (hφ : ∀ a : ℂ, (∀ n : ℤ, a ≠ n) → QuotientAddGroup.mk (a + r - 1) = g →
      φ (highestWeightModule r a) = c • 𝟙 _)
    {V : UnrolledWeightModule r} (hV : weightDegree g V) : φ V = c • 𝟙 V := by
  obtain ⟨n, a, ha, B, ⟨hB⟩, ⟨e⟩⟩ :=
    exists_decomposition_highestWeightModule (noIntegralWeight_of_weightDegree hg hV)
  have hdeg : ∀ i, (QuotientAddGroup.mk (a i + r - 1) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g :=
    fun i => hV _ ((ha i).2 _ ((Submodule.ne_bot_iff _).2 ⟨_, (top_mem_weightSpace_and_E (a i)).1,
      fun h => one_ne_zero (α := ℂ) ((Pi.single_eq_same (M := fun _ : Fin r => ℂ) _ 1).symm.trans
        (congrFun h ⟨0, NeZero.pos r⟩))⟩))
  have hpt : φ B.pt = c • 𝟙 B.pt := hB.isColimit.hom_ext fun j => by
    show B.ι j.as ≫ φ B.pt = B.ι j.as ≫ (c • 𝟙 B.pt)
    rw [← nat, hφ _ (ha j.as).1 (hdeg j.as), Linear.smul_comp, Category.id_comp, Linear.comp_smul,
      Category.comp_id]
  rw [← cancel_mono e.hom, nat, hpt, Linear.comp_smul, Category.comp_id, Linear.smul_comp,
    Category.id_comp]

/-- The blow-up identity for a circle of framing `+1`. -/
theorem sum_encircledPlus_of_weightDegree {α : ℂ} (hα : ∀ n : ℤ, α ≠ n)
    {V : UnrolledWeightModule r} (hV : weightDegree (QuotientAddGroup.mk α) V) :
    encircledPlus (kirbyColour r α) V = deltaPlus r • 𝟙 V := by
  have hg : (QuotientAddGroup.mk α : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ∉ Set.range fun n : ℤ =>
      (QuotientAddGroup.mk (n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
    rintro ⟨n, hn⟩
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 hn)
    refine hα (n + 2 * k) ?_
    simp only [zsmul_eq_mul] at hk
    push_cast; linear_combination -hk
  refine eq_smul_id_of_natural hg (fun W => encircledPlus (kirbyColour r α) W)
    (fun f => ?_) (fun a ha h => ?_) hV
  · simp only [encircledPlus, Finsupp.sum, Preadditive.sum_comp, Preadditive.comp_sum,
      Linear.smul_comp,
      Linear.comp_smul, encircledPlusBy_naturality]
  · obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h)
    rw [deltaPlus_eq]
    refine sum_encircledPlus ha (m := k) ?_
    simp only [zsmul_eq_mul] at hk
    linear_combination -hk

/-- The blow-up identity for a circle of framing `-1`. -/
theorem sum_encircledMinus_of_weightDegree {α : ℂ} (hα : ∀ n : ℤ, α ≠ n)
    {V : UnrolledWeightModule r} (hV : weightDegree (QuotientAddGroup.mk α) V) :
    encircledMinus (kirbyColour r α) V = deltaMinus r • 𝟙 V := by
  have hg : (QuotientAddGroup.mk α : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ∉ Set.range fun n : ℤ =>
      (QuotientAddGroup.mk (n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
    rintro ⟨n, hn⟩
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 hn)
    refine hα (n + 2 * k) ?_
    simp only [zsmul_eq_mul] at hk
    push_cast; linear_combination -hk
  refine eq_smul_id_of_natural hg
    (fun W => encircledMinus (kirbyColour r α) W)
    (fun f => ?_) (fun a ha h => ?_) hV
  · simp only [encircledMinus, Finsupp.sum, Preadditive.sum_comp, Preadditive.comp_sum,
      Linear.smul_comp,
      Linear.comp_smul, encircledMinusBy_naturality]
  · obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h)
    rw [deltaMinus_eq]
    refine sum_encircledMinus ha (m := k) ?_
    simp only [zsmul_eq_mul] at hk
    linear_combination -hk

end UnrolledWeightModule

end Canon
