import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.Loops
import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.Multiplicity

/-!
# The dual colour and orthogonality of colours

An endomorphism that is idempotent up to a scalar and has only scalar endomorphisms of its image
has the character of one colour. So the transpose of a colour is a colour, the dual one. The
trivial colour occurs in a product of two colours exactly if they are dual, and then once.

## Main definitions

* `Canon.RepQFd.ColourFamily.dualColour`: the colour of the transpose of a colour.

## Main statements

* `Canon.RepQFd.ColourFamily.colourCharacter_zero`
* `Canon.RepQFd.ColourFamily.multiplicity_mul`
-/

open scoped TensorProduct LaurentPolynomial
open CategoryTheory MonoidalCategory ExactPairing

noncomputable section

namespace Canon

section Category

universe v₁ u₁

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- Bending a strand is injective. -/
theorem coevaluation_comp_whiskerLeft_injective {A A' Z : C} [ExactPairing A A'] :
    Function.Injective fun f : A' ⟶ Z => η_ A A' ≫ A ◁ f := fun f g e => by
  have key : ∀ h : A' ⟶ Z, tensorLeftHomEquiv (𝟙_ C) A A' Z ((ρ_ A').hom ≫ h) =
      η_ A A' ≫ A ◁ h := fun h => by
    change (λ_ (𝟙_ C)).inv ≫ η_ A A' ▷ (𝟙_ C) ≫ (α_ A A' (𝟙_ C)).hom ≫ A ◁ ((ρ_ A').hom ≫ h) = _
    monoidal
  have := (tensorLeftHomEquiv (𝟙_ C) A A' Z).injective ((key f).trans (e.trans (key g).symm))
  exact (cancel_epi _).1 this

end Category

namespace RepQFd

open WeightRepresentation

universe v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X} {d : ℕ}

section Linear

variable {V W : RepQFd R d}

theorem smul_tensorHom_smul (a b : ℤ[T;T⁻¹]) (f : V ⟶ V) (g : W ⟶ W) :
    (a • f) ⊗ₘ (b • g) = (a * b) • (f ⊗ₘ g) :=
  InducedCategory.hom_ext (hom_ext (TensorProduct.ext' fun x y =>
    TensorProduct.smul_tmul_smul a b (f.hom.toLinearMap x) (g.hom.toLinearMap y)))

theorem rightAdjointMate_smul (c : ℤ[T;T⁻¹]) (f : V ⟶ V) : (c • f)ᘁ = c • fᘁ := by
  refine InducedCategory.hom_ext (hom_ext ?_)
  change ((c • f)ᘁ).hom.toLinearMap = c • (fᘁ).hom.toLinearMap
  rw [rightAdjointMate_apply, rightAdjointMate_apply]
  exact LinearMap.ext fun φ => LinearMap.ext fun x =>
    map_smul (φ : Module.Dual ℤ[T;T⁻¹] V.obj.space) c (f.hom.toLinearMap x)

theorem smul_hom_eq_zero {c : ℤ[T;T⁻¹]} {f : V ⟶ W} (h : c • f = 0) : c = 0 ∨ f = 0 :=
  (smul_eq_zero.1 (congrArg (fun g : V ⟶ W => g.hom.toLinearMap) h)).imp_right
    fun e => InducedCategory.hom_ext (hom_ext e)

theorem comp_self_tensorHom {P : V ⟶ V} {Q : W ⟶ W} {a b : ℤ[T;T⁻¹]} (hP : P ≫ P = a • P)
    (hQ : Q ≫ Q = b • Q) : (P ⊗ₘ Q) ≫ (P ⊗ₘ Q) = (a * b) • (P ⊗ₘ Q) := by
  rw [tensorHom_comp_tensorHom, hP, hQ, smul_tensorHom_smul]

theorem comp_self_rightAdjointMate {P : V ⟶ V} {a : ℤ[T;T⁻¹]} (hP : P ≫ P = a • P) :
    Pᘁ ≫ Pᘁ = a • Pᘁ := by
  rw [← comp_rightAdjointMate, hP, rightAdjointMate_smul]

theorem eq_zero_of_rightAdjointMate_eq_zero {P : V ⟶ V} (h : Pᘁ = 0) : P = 0 := by
  refine InducedCategory.hom_ext (hom_ext (LinearMap.ext fun x => ?_))
  refine (Module.forall_dual_apply_eq_zero_iff ℤ[T;T⁻¹] _).1 fun φ => ?_
  have e := LinearMap.congr_fun
    (congrArg (fun g : Vᘁ ⟶ Vᘁ => g.hom.toLinearMap) h) φ
  rw [rightAdjointMate_apply] at e
  exact LinearMap.congr_fun e x

end Linear

variable [Module.Free ℤ X] [Module.Finite ℤ X] (F : ColourFamily R d)

namespace ColourFamily

variable {N : ℕ}

open Classical in
/-- An endomorphism idempotent up to a scalar whose image has only scalar endomorphisms has the
character of a colour. -/
theorem exists_character_eq_colourCharacter (hD : D.IsFiniteType) (hd : 0 < d) {V : RepQFd R d}
    {P : V ⟶ V} {r : ℤ[T;T⁻¹]} (hr : r ≠ 0) (hP : P ≫ P = r • P) (hP0 : P ≠ 0)
    (hcorner : ∀ g : V ⟶ V, ∃ s t : ℤ[T;T⁻¹], s ≠ 0 ∧ s • (P ≫ g ≫ P) = t • P) :
    ∃ μ ∈ F.colours (level V),
      character P = algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) r • F.colourCharacter μ := by
  have hq := extension_parameter_pow_ne_one hd
  let φ : ℤ[T;T⁻¹] →+* FractionRing ℤ[T;T⁻¹] := algebraMap _ _
  set Q := mapBaseChange (FractionRing ℤ[T;T⁻¹]) P.hom with hQ
  have hrK : φ r ≠ 0 := by simpa [φ] using hr
  have hQQ : Q ≫ Q = φ r • Q := by
    rw [hQ, ← mapBaseChange_comp, ← mapBaseChange_smul]
    exact congrArg (fun g : V ⟶ V => mapBaseChange _ g.hom) hP
  have hQ0 : Q ≠ 0 := fun e => hP0 (InducedCategory.hom_ext
    (mapBaseChange_injective (e.trans
      (hom_ext (LinearMap.baseChange_zero (A := FractionRing ℤ[T;T⁻¹]))).symm)))
  obtain ⟨n, h, p, hsum⟩ := exists_sum_eq_id hD hq (extension V)
  obtain ⟨k, hk⟩ : ∃ k, (Q ≫ p k) ≫ (h k).generated.incl ≫ Q ≠ 0 := by
    by_contra! h0
    refine hQ0 ((smul_eq_zero.1 (?_ : φ r • Q = 0)).resolve_left hrK)
    rw [← hQQ]
    calc Q ≫ Q = Q ≫ (∑ k, p k ≫ (h k).generated.incl) ≫ Q := by rw [hsum, Category.id_comp]
      _ = 0 := by
        simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
        exact Finset.sum_eq_zero fun k _ => by simpa [Category.assoc] using h0 k
  obtain ⟨a, ha⟩ : ∃ a : FractionRing ℤ[T;T⁻¹],
      (Q ≫ p k) ≫ (h k).generated.incl ≫ Q = a • Q := by
    obtain ⟨c, hc, g, hg⟩ := exists_smul_eq_mapBaseChange (p k ≫ (h k).generated.incl)
    obtain ⟨s, t, hs, hst⟩ := hcorner ⟨g⟩
    have hcs : φ (c * s) ≠ 0 := by simpa [φ] using mul_ne_zero hc hs
    refine ⟨(φ (c * s))⁻¹ * φ t, smul_right_injective _ hcs ?_⟩
    dsimp only
    rw [smul_smul, mul_inv_cancel_left₀ hcs, hQ, ← mapBaseChange_smul,
      ← show mapBaseChange (FractionRing ℤ[T;T⁻¹]) (s • (P.hom ≫ g ≫ P.hom)) =
          mapBaseChange (FractionRing ℤ[T;T⁻¹]) (t • P.hom) from
        congrArg (fun f : V ⟶ V => mapBaseChange _ f.hom) hst,
      mapBaseChange_smul, mapBaseChange_comp, mapBaseChange_comp, ← hg, map_mul, mul_comm,
      mul_smul, Linear.smul_comp, Linear.comp_smul]
    simp only [Category.assoc]
    rfl
  obtain ⟨l, hl⟩ := (h k).exists_smul_id_eq hD ((h k).generated.incl ≫ Q ≫ p k)
  have ha0 : a ≠ 0 := fun e => hk (by rw [ha, e, zero_smul])
  have hal : l = a := by
    have e₁ : ((Q ≫ p k) ≫ (h k).generated.incl ≫ Q) ≫ (Q ≫ p k) ≫ (h k).generated.incl ≫ Q =
        (a * a * φ r) • Q := by
      rw [ha, Linear.smul_comp, Linear.comp_smul, hQQ, smul_smul, smul_smul, mul_assoc]
    have e₂ : ((Q ≫ p k) ≫ (h k).generated.incl ≫ Q) ≫ (Q ≫ p k) ≫ (h k).generated.incl ≫ Q =
        (φ r * l * a) • Q := by
      calc _ = (Q ≫ p k) ≫ ((h k).generated.incl ≫ (Q ≫ Q) ≫ p k) ≫
            (h k).generated.incl ≫ Q := by simp only [Category.assoc]
        _ = _ := by
          rw [hQQ, Linear.smul_comp, Linear.comp_smul, ← hl, smul_smul, Linear.smul_comp,
            Category.id_comp, Linear.comp_smul, ha, smul_smul]
    have e := smul_left_injective (FractionRing ℤ[T;T⁻¹]) hQ0 (e₂.symm.trans e₁)
    exact mul_left_cancel₀ hrK (mul_right_cancel₀ ha0 (e.trans (by ring)))
  refine ⟨(h k).weight, F.weight_mem V (h k), AddMonoidAlgebra.ext (Finsupp.ext fun ν => ?_)⟩
  rw [coeff_character, ← weightTrace_mapBaseChange, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
    ← F.weightTrace_id_rep hD hd (h k) (F.weight_mem V (h k)) ν, smul_eq_mul]
  change weightTrace Q ν = φ r * weightTrace (𝟙 (h k).rep) ν
  have e := weightTrace_comp_comm (Q ≫ p k) ((h k).generated.incl ≫ Q) ν
  rw [ha, WeightRepresentation.weightTrace_smul, Category.assoc, ← Category.assoc Q Q, hQQ,
    Linear.smul_comp, Linear.comp_smul, ← hl, smul_smul,
    WeightRepresentation.weightTrace_smul, hal, mul_comm (φ r) a, mul_assoc] at e
  exact mul_left_cancel₀ ha0 e

/-- The unit has the character of the trivial colour, which is one. -/
theorem colourCharacter_zero (hD : D.IsFiniteType) (hd : 0 < d) :
    F.colourCharacter (0 : X) = 1 := by
  have hne : (𝟙 (𝟙_ (RepQFd R d))) ≠ 0 := fun e => one_ne_zero (α := ℤ[T;T⁻¹])
    (LinearMap.congr_fun (congrArg (fun g : 𝟙_ (RepQFd R d) ⟶ 𝟙_ _ => g.hom.toLinearMap) e)
      (1 : ℤ[T;T⁻¹]))
  obtain ⟨μ, hμ, e⟩ := F.exists_character_eq_colourCharacter hD hd
    (P := 𝟙 (𝟙_ (RepQFd R d))) one_ne_zero (by rw [Category.comp_id, one_smul]) hne fun g =>
      ⟨1, g.hom.toLinearMap (1 : ℤ[T;T⁻¹]), one_ne_zero, by
        rw [Category.id_comp, Category.comp_id, one_smul]
        refine InducedCategory.hom_ext (hom_ext (LinearMap.ext_ring ?_))
        exact (mul_one (show ℤ[T;T⁻¹] from g.hom.toLinearMap (1 : ℤ[T;T⁻¹]))).symm⟩
  rw [level_unit] at hμ
  obtain rfl : μ = 0 := by
    have h0 := Finset.sum_eq_zero_iff.1 (Nat.le_zero.1 (F.weightNorm_le hμ))
    refine (RootDatum.latticeBasis X).repr.injective (Finsupp.ext fun i => ?_)
    simpa using h0 i (Finset.mem_univ i)
  rw [character_id_unit, map_one, one_smul] at e
  exact e.symm

/-- The transpose of a colour has the character of a colour of no higher level. -/
theorem exists_dual (hD : D.IsFiniteType) (hd : 0 < d) {μ : X} (hμ : μ ∈ F.colours N) :
    ∃ μ' ∈ F.colours N, character ((F.proj μ)ᘁ) =
      algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (F.scalar μ) • F.colourCharacter μ' := by
  obtain ⟨w₀, hc⟩ := F.exists_isColour hμ
  have hne : (F.proj μ)ᘁ ≠ 0 := fun e => by
    have h := hc.apply_vec
    rw [eq_zero_of_rightAdjointMate_eq_zero e] at h
    exact hc.ne_zero ((smul_eq_zero.1 h.symm).resolve_left hc.scalar_ne_zero)
  have hcorner : ∀ g : (F.obj μ)ᘁ ⟶ (F.obj μ)ᘁ, ∃ s t : ℤ[T;T⁻¹],
      s ≠ 0 ∧ s • ((F.proj μ)ᘁ ≫ g ≫ (F.proj μ)ᘁ) = t • (F.proj μ)ᘁ := fun g => by
    obtain ⟨s, t, hs, hst⟩ :=
      F.exists_smul_comp_tensorHom hμ (η_ (F.obj μ) (F.obj μ)ᘁ ≫ (F.obj μ) ◁ g)
    refine ⟨s * F.scalar μ, t * F.scalar μ, mul_ne_zero hs (F.scalar_ne_zero μ),
      coevaluation_comp_whiskerLeft_injective (A := F.obj μ) ?_⟩
    have h₁ : η_ (F.obj μ) (F.obj μ)ᘁ ≫ (F.obj μ) ◁ ((F.proj μ)ᘁ ≫ g ≫ (F.proj μ)ᘁ) =
        (η_ (F.obj μ) (F.obj μ)ᘁ ≫ (F.obj μ) ◁ g) ≫ (F.proj μ ⊗ₘ (F.proj μ)ᘁ) := by
      rw [tensorHom_def, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
        ← Category.assoc, coevaluation_comp_rightAdjointMate, Category.assoc, Category.assoc,
        whisker_exchange_assoc, ← whisker_exchange_assoc]
    have h₂ : η_ (F.obj μ) (F.obj μ)ᘁ ≫ (F.obj μ) ◁ (F.proj μ)ᘁ =
        η_ (F.obj μ) (F.obj μ)ᘁ ≫ F.proj μ ▷ (F.obj μ)ᘁ := coevaluation_comp_rightAdjointMate _
    have hsmul : ∀ (c : ℤ[T;T⁻¹]) (f : (F.obj μ)ᘁ ⟶ (F.obj μ)ᘁ),
        η_ (F.obj μ) (F.obj μ)ᘁ ≫ (F.obj μ) ◁ (c • f) =
          c • (η_ (F.obj μ) (F.obj μ)ᘁ ≫ (F.obj μ) ◁ f) := fun c f => by
      rw [← Linear.comp_smul]
      refine congrArg (η_ (F.obj μ) (F.obj μ)ᘁ ≫ ·) ?_
      exact InducedCategory.hom_ext (hom_ext (TensorProduct.ext' fun x y =>
        TensorProduct.tmul_smul c x (f.hom.toLinearMap y)))
    dsimp only
    rw [hsmul, hsmul, h₁, h₂, mul_comm s, mul_comm t, mul_smul, mul_smul, hst]
  obtain ⟨μ', hμ', e⟩ := F.exists_character_eq_colourCharacter hD hd (P := (F.proj μ)ᘁ)
    (F.scalar_ne_zero μ) (comp_self_rightAdjointMate (F.proj_comp μ)) hne hcorner
  exact ⟨μ', F.colours_mono ((level_rightDual _).trans (F.level_obj hμ)) hμ', e⟩

open Classical in
/-- The dual colour. -/
def dualColour (hD : D.IsFiniteType) (hd : 0 < d) (μ : X) : X :=
  if h : ∃ N, μ ∈ F.colours N then (F.exists_dual hD hd h.choose_spec).choose else μ

variable (hD : D.IsFiniteType) (hd : 0 < d)

theorem colourCharacter_injOn {μ μ' : X} {N' : ℕ} (hμ : μ ∈ F.colours N)
    (hμ' : μ' ∈ F.colours N') (hD : D.IsFiniteType)
    (h : F.colourCharacter μ = F.colourCharacter μ') : μ = μ' :=
  congrArg Subtype.val ((F.linearIndependent_colourCharacter hD).injective
    (a₁ := ⟨μ, N, hμ⟩) (a₂ := ⟨μ', N', hμ'⟩) h)

theorem character_rightAdjointMate_proj {μ : X} (hμ : μ ∈ F.colours N) :
    character ((F.proj μ)ᘁ) = algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (F.scalar μ) •
      F.colourCharacter (F.dualColour hD hd μ) := by
  rw [dualColour, dif_pos ⟨N, hμ⟩]
  exact (F.exists_dual hD hd (⟨N, hμ⟩ : ∃ N, μ ∈ F.colours N).choose_spec).choose_spec.2

theorem dualColour_mem {μ : X} (hμ : μ ∈ F.colours N) : F.dualColour hD hd μ ∈ F.colours N := by
  obtain ⟨μ', hμ', e⟩ := F.exists_dual hD hd hμ
  rw [F.character_rightAdjointMate_proj hD hd hμ] at e
  have hs : algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (F.scalar μ) ≠ 0 := by
    simpa using F.scalar_ne_zero μ
  have hd' : ∃ N', F.dualColour hD hd μ ∈ F.colours N' := by
    rw [dualColour, dif_pos ⟨N, hμ⟩]
    exact ⟨_, (F.exists_dual hD hd (⟨N, hμ⟩ : ∃ N, μ ∈ F.colours N).choose_spec).choose_spec.1⟩
  rwa [F.colourCharacter_injOn hd'.choose_spec hμ' hD (smul_right_injective _ hs e)]

/-- The dual colour has the character with opposite weights. -/
theorem coeff_colourCharacter_dualColour {μ : X} (hμ : μ ∈ F.colours N) (ν : X) :
    (F.colourCharacter (F.dualColour hD hd μ)).coeff ν = (F.colourCharacter μ).coeff (-ν) := by
  have hs : algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (F.scalar μ) ≠ 0 := by
    simpa using F.scalar_ne_zero μ
  rw [← inv_smul_smul₀ hs (F.colourCharacter (F.dualColour hD hd μ)),
    ← F.character_rightAdjointMate_proj hD hd hμ, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
    coeff_character_rightAdjointMate, colourCharacter, AddMonoidAlgebra.coeff_smul,
    Finsupp.smul_apply]

theorem dualColour_dualColour {μ : X} (hμ : μ ∈ F.colours N) :
    F.dualColour hD hd (F.dualColour hD hd μ) = μ := by
  have h := F.dualColour_mem hD hd hμ
  refine F.colourCharacter_injOn (F.dualColour_mem hD hd h) hμ hD
    (AddMonoidAlgebra.ext (Finsupp.ext fun ν => ?_))
  rw [F.coeff_colourCharacter_dualColour hD hd h, F.coeff_colourCharacter_dualColour hD hd hμ,
    neg_neg]

theorem dualColour_zero : F.dualColour hD hd 0 = 0 := by
  classical
  have h := F.zero_mem 0
  refine F.colourCharacter_injOn (F.dualColour_mem hD hd h) h hD
    (AddMonoidAlgebra.ext (Finsupp.ext fun ν => ?_))
  rw [F.coeff_colourCharacter_dualColour hD hd h, F.colourCharacter_zero hD hd,
    AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
    Finsupp.single_apply]
  simp [eq_comm]

section Orthogonality

variable {b : X →ₗ[ℤ] X →ₗ[ℤ] ℤ} [BraidedCategory (RepQFd R d)] [RibbonCategory (RepQFd R d)]

open Classical in
/-- The trivial colour occurs in the product of two colours once if they are dual and not
otherwise. -/
theorem multiplicity_mul (hb : R.IsBraidingForm d b)
    (hbr : RepQFd.IsStandardBraiding (R := R) (d := d) b) {μ μ' : X}
    (hμ : μ ∈ F.colours N) (hμ' : μ' ∈ F.colours N) :
    F.multiplicity hD (F.colourCharacter μ * F.colourCharacter μ') =
      if μ' = F.dualColour hD hb.pos μ then 1 else 0 := by
  have hd := hb.pos
  set ν := F.dualColour hD hd μ' with hν
  have hνm : ν ∈ F.colours N := F.dualColour_mem hD hd hμ'
  have hiff : μ' = F.dualColour hD hd μ ↔ μ = ν := by
    constructor
    · rintro rfl
      exact (F.dualColour_dualColour hD hd hμ).symm
    · rintro rfl
      exact (F.dualColour_dualColour hD hd hμ').symm
  let φ : ℤ[T;T⁻¹] →+* FractionRing ℤ[T;T⁻¹] := algebraMap _ _
  have hr : F.scalar μ * F.scalar ν ≠ 0 := mul_ne_zero (F.scalar_ne_zero _) (F.scalar_ne_zero _)
  have hrK : φ (F.scalar μ * F.scalar ν) ≠ 0 := by simpa [φ] using hr
  have hsμ : φ (F.scalar μ) ≠ 0 := by simpa [φ] using F.scalar_ne_zero μ
  set P : F.obj μ ⊗ (F.obj ν)ᘁ ⟶ _ := F.proj μ ⊗ₘ (F.proj ν)ᘁ with hPdef
  have hchar : character P = φ (F.scalar μ * F.scalar ν) •
      (F.colourCharacter μ * F.colourCharacter μ') := by
    have e : character (F.proj μ) = φ (F.scalar μ) • F.colourCharacter μ :=
      (smul_inv_smul₀ hsμ _).symm
    rw [hPdef, character_tensorHom, e, F.character_rightAdjointMate_proj hD hd hνm,
      F.dualColour_dualColour hD hd hμ', map_mul, smul_mul_smul_comm]
  have hPP := comp_self_tensorHom (F.proj_comp μ) (comp_self_rightAdjointMate (F.proj_comp ν))
  have hcount := F.finrank_range_leftComp hD hd hr hPP
  rw [← hPdef, hchar, map_smul, smul_eq_mul, inv_mul_cancel_left₀ hrK] at hcount
  rw [← hcount, if_congr hiff rfl rfl]
  set M := LinearMap.range (Linear.leftComp ℤ[T;T⁻¹] (𝟙_ (RepQFd R d)) P)
  by_cases hne : μ = ν
  swap
  · rw [if_neg hne]
    suffices h : M = ⊥ by rw [h, finrank_bot, Nat.cast_zero]
    refine LinearMap.range_eq_bot.2 (LinearMap.ext fun ψ => ?_)
    change P ≫ ψ = 0
    by_contra h0
    obtain ⟨θ, hθ⟩ := exists_pairing_ne_zero hD hd _ h0
    refine hθ ?_
    rw [← Category.assoc, hPdef, F.comp_tensorHom_eq_zero hD hd hμ hνm hne θ, Limits.zero_comp]
  rw [if_pos hne]
  clear_value ν
  clear hν
  subst ν
  set ω : 𝟙_ (RepQFd R d) ⟶ F.obj μ ⊗ (F.obj μ)ᘁ :=
    η_ (F.obj μ) (F.obj μ)ᘁ ≫ F.proj μ ▷ (F.obj μ)ᘁ with hω
  let ev : M →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹] :=
    { toFun := fun m => (ω ≫ m.1).hom.toLinearMap (1 : ℤ[T;T⁻¹])
      map_add' := fun m m' => by
        change (ω ≫ (m.1 + m'.1)).hom.toLinearMap (1 : ℤ[T;T⁻¹]) = _
        rw [Preadditive.comp_add]
        rfl
      map_smul' := fun c m => by
        change (ω ≫ (c • m.1)).hom.toLinearMap (1 : ℤ[T;T⁻¹]) = _
        rw [Linear.comp_smul]
        rfl }
  have hev : Function.Injective ev := by
    refine (injective_iff_map_eq_zero ev).2 ?_
    rintro ⟨m, ψ, rfl⟩ h0
    have h1 : ω ≫ P ≫ ψ = 0 := InducedCategory.hom_ext (hom_ext (LinearMap.ext_ring h0))
    refine Subtype.ext ?_
    change P ≫ ψ = 0
    by_contra hne
    obtain ⟨θ, hθ⟩ := exists_pairing_ne_zero hD hd _ hne
    obtain ⟨s, t, hs, hst⟩ := F.exists_smul_comp_tensorHom hμ θ
    refine hθ (((smul_hom_eq_zero (c := s * (F.scalar μ * F.scalar μ)) ?_)).resolve_left
      (mul_ne_zero hs hr))
    calc (s * (F.scalar μ * F.scalar μ)) • (θ ≫ P ≫ ψ)
        = (s • (θ ≫ P)) ≫ P ≫ ψ := by
          rw [mul_smul, ← Linear.comp_smul, ← Linear.smul_comp]
          have hP2 : (F.scalar μ * F.scalar μ) • (P ≫ ψ) = P ≫ P ≫ ψ := by
            rw [← Linear.smul_comp, ← show P ≫ P = (F.scalar μ * F.scalar μ) • P from hPP,
              Category.assoc]
          rw [hP2]
          simp only [Category.assoc, Linear.smul_comp]
      _ = 0 := by rw [hPdef, hst, Linear.smul_comp, h1, smul_zero]
  have hle := LinearMap.finrank_le_finrank_of_injective hev
  rw [Module.finrank_self] at hle
  suffices hpos : 0 < Module.finrank ℤ[T;T⁻¹] M by
    rw [show Module.finrank ℤ[T;T⁻¹] M = 1 by omega, Nat.cast_one]
  rw [finrank_range_leftComp_extension]
  have := finiteDimensional_hom (extension (F.obj μ ⊗ (F.obj μ)ᘁ)) (extension (𝟙_ (RepQFd R d)))
  obtain ⟨w₀, hc⟩ := F.exists_isColour hμ
  refine Module.finrank_pos_iff_exists_ne_zero.2
    ⟨⟨_, mapBaseChange _ (RibbonCategory.leftEvaluation (F.obj μ)).hom, rfl⟩, fun e => ?_⟩
  have e' : P ≫ RibbonCategory.leftEvaluation (F.obj μ) = 0 := InducedCategory.hom_ext
    (mapBaseChange_injective (K := FractionRing ℤ[T;T⁻¹]) (((mapBaseChange_comp _ _ _).trans
      (congrArg Subtype.val e)).trans
        (hom_ext (LinearMap.baseChange_zero (A := FractionRing ℤ[T;T⁻¹]))).symm))
  refine hc.leftEvaluation_ne_zero hD hb hbr ((smul_hom_eq_zero (c := F.scalar μ) ?_).resolve_left
    (F.scalar_ne_zero μ))
  calc F.scalar μ • (η_ (F.obj μ) (F.obj μ)ᘁ ≫ F.proj μ ▷ (F.obj μ)ᘁ ≫
        RibbonCategory.leftEvaluation (F.obj μ))
      = η_ (F.obj μ) (F.obj μ)ᘁ ≫ P ≫ RibbonCategory.leftEvaluation (F.obj μ) := by
        rw [hPdef, tensorHom_def', Category.assoc, ← Category.assoc (η_ _ _) (_ ◁ _),
          coevaluation_comp_rightAdjointMate, Category.assoc, ← comp_whiskerRight_assoc,
          F.proj_comp, ← Linear.comp_smul, ← Linear.smul_comp]
        refine congrArg (η_ (F.obj μ) (F.obj μ)ᘁ ≫ ·) (congrArg (· ≫ _) ?_)
        exact InducedCategory.hom_ext (hom_ext (TensorProduct.ext' fun x y =>
          TensorProduct.smul_tmul' _ _ _))
    _ = 0 := by rw [e', Limits.comp_zero]

end Orthogonality

end ColourFamily

end RepQFd

end Canon

end
