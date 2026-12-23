import Canon.Skein.Cluster.FockGoncharov.PositiveSpace.Sanity

noncomputable section

namespace PositiveSpaceSanity

open CategoryTheory AlgebraicGeometry

namespace CharacterExt

/-- Every Laurent polynomial is a difference of two with non-negative coefficients. -/
theorem exists_sub_nonneg {Λ : Type} [AddCommGroup Λ] (b : AddMonoidAlgebra ℚ Λ) :
    ∃ p q : AddMonoidAlgebra ℚ Λ, (∀ v, 0 ≤ p.coeff v) ∧ (∀ v, 0 ≤ q.coeff v) ∧ b = p - q := by
  classical
  induction b using AddMonoidAlgebra.induction with
  | zero => exact ⟨0, 0, fun _ => le_rfl, fun _ => le_rfl, by rw [sub_zero]⟩
  | single_add m r x hm hr ih =>
    obtain ⟨p, q, hp, hq, rfl⟩ := ih
    have hs : ∀ c : ℚ, 0 ≤ c → ∀ v, 0 ≤ (AddMonoidAlgebra.single m c).coeff v := fun c hc v => by
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs <;> linarith
    rcases le_total 0 r with h | h
    · refine ⟨.single m r + p, q, fun v => ?_, hq, by abel⟩
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      exact add_nonneg (hs r h v) (hp v)
    · refine ⟨p, .single m (-r) + q, hp, fun v => ?_, ?_⟩
      · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        exact add_nonneg (hs (-r) (by linarith) v) (hq v)
      · rw [AddMonoidAlgebra.single_neg]
        abel

section OfPositiveMap

variable {H₁ H₂ : PositiveTorus} (ψ : PositiveMap H₁ H₂)

/-- `ψ^* X^0 = 1`. -/
theorem pullback_character_zero :
    (ψ.pullback (H₂.character 0) : (torusScheme ℚ H₁.Λ).functionField) = 1 := by
  have e := ψ.map_mul' (H₂.character 0) (H₂.character 0) (H₂.character 0) (by
    change algebraMap _ _ _ = algebraMap _ _ _ * algebraMap _ _ _
    rw [← map_mul, AddMonoidAlgebra.single_mul_single, add_zero, mul_one])
  exact mul_left_cancel₀ (latticeTorus.ne_zero_of_mem_positiveRationalFunctions
    (ψ.pullback (H₂.character 0)).2) (e.symm.trans (mul_one _).symm)

theorem pullback_character_add (v w : H₂.Λ) :
    (ψ.pullback (H₂.character (v + w)) : (torusScheme ℚ H₁.Λ).functionField) =
      ψ.pullback (H₂.character v) * ψ.pullback (H₂.character w) :=
  ψ.map_mul' _ _ _ (by
    change algebraMap _ _ _ = algebraMap _ _ _ * algebraMap _ _ _
    rw [← map_mul, AddMonoidAlgebra.single_mul_single, mul_one])

/-- `ℚ[Λ₂] → ℚ(Λ₁)`, `X^v ↦ ψ^* X^v`. -/
def charRingHom : AddMonoidAlgebra ℚ H₂.Λ →+* (torusScheme ℚ H₁.Λ).functionField :=
  AddMonoidAlgebra.liftNCRingHom
    ((algebraMap (AddMonoidAlgebra ℚ H₁.Λ) _).comp AddMonoidAlgebra.singleZeroRingHom)
    { toFun := fun x => (ψ.pullback (H₂.character x.toAdd) : (torusScheme ℚ H₁.Λ).functionField)
      map_one' := pullback_character_zero ψ
      map_mul' := fun x y => pullback_character_add ψ x.toAdd y.toAdd }
    (fun _ _ => Commute.all _ _)

theorem charRingHom_single (v : H₂.Λ) :
    charRingHom ψ (.single v 1) = (ψ.pullback (H₂.character v) :
      (torusScheme ℚ H₁.Λ).functionField) := by
  rw [charRingHom, AddMonoidAlgebra.liftNCRingHom_single, map_one, one_mul]
  rfl

theorem charRingHom_mem (v : H₂.Λ) : charRingHom ψ (.single v 1) ∈ H₁.positiveFunctions := by
  rw [charRingHom_single]
  exact (ψ.pullback _).2

/-- `ψ^*(a / b) = θ(a) / θ(b)`, `θ = charRingHom ψ`. -/
theorem pullback_eq_div (f : H₂.positiveFunctions) {a b : AddMonoidAlgebra ℚ H₂.Λ} (hb : b ≠ 0)
    (hb' : ∀ v, 0 ≤ b.coeff v)
    (h : (f : (torusScheme ℚ H₂.Λ).functionField) * algebraMap _ _ b = algebraMap _ _ a) :
    (ψ.pullback f : (torusScheme ℚ H₁.Λ).functionField) =
      charRingHom ψ a / charRingHom ψ b := by
  have hθ := charRingHom_mem ψ
  have e : (ψ.pullback f : (torusScheme ℚ H₁.Λ).functionField) =
      ((positiveMapOfRingHom hθ).pullback f : (torusScheme ℚ H₁.Λ).functionField) := by
    refine eq_of_character (fun f => (ψ.pullback f : (torusScheme ℚ H₁.Λ).functionField))
      (fun f => ((positiveMapOfRingHom hθ).pullback f : (torusScheme ℚ H₁.Λ).functionField))
      ψ.map_add' (positiveMapOfRingHom hθ).map_add' ψ.map_mul'
      (positiveMapOfRingHom hθ).map_mul' ?_ ?_ f
    · intro g' a b e
      exact mul_right_cancel₀
        (latticeTorus.ne_zero_of_mem_positiveRationalFunctions (ψ.pullback g').2) e
    · intro v
      change _ = ofRingHomValue (charRingHom ψ) _
      rw [ofRingHomValue_eq hθ _ (a := .single v 1) (b := 1)
        (by rw [map_one]; exact one_ne_zero) (by rw [map_one, mul_one]; rfl), map_one, div_one,
        charRingHom_single]
  rw [e]
  exact ofRingHomValue_eq hθ f (ofRingHom_ne_zero hθ hb hb') h

/-- For `a ≠ 0` with non-negative coefficients, `θ(a) = ψ^*(a)`. -/
theorem charRingHom_eq_pullback {a : AddMonoidAlgebra ℚ H₂.Λ} (ha : a ≠ 0)
    (ha' : ∀ v, 0 ≤ a.coeff v) :
    charRingHom ψ a = (ψ.pullback ⟨_, algebraMap_mem ha ha'⟩ :
      (torusScheme ℚ H₁.Λ).functionField) := by
  have hone : ∀ v, 0 ≤ (1 : AddMonoidAlgebra ℚ H₂.Λ).coeff v := fun v => by
    classical
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> norm_num
  rw [pullback_eq_div ψ ⟨_, algebraMap_mem ha ha'⟩ (a := a) (b := 1) one_ne_zero hone
    (by rw [map_one, mul_one]), map_one, div_one]

end OfPositiveMap

section OfIso

variable {H₁ H₂ : PositiveTorus} (i : H₁ ≅ H₂)

theorem pullback_inv_hom (f : H₂.positiveFunctions) : i.inv.pullback (i.hom.pullback f) = f :=
  congrArg (fun φ : H₂ ⟶ H₂ => φ.pullback f) i.inv_hom_id

theorem charRingHom_injective : Function.Injective (charRingHom i.hom) := by
  rw [injective_iff_map_eq_zero]
  intro b hb
  obtain ⟨p, q, hp, hq, rfl⟩ := exists_sub_nonneg b
  rw [map_sub, sub_eq_zero] at hb
  have hθ := charRingHom_mem i.hom
  by_cases hp0 : p = 0
  · by_cases hq0 : q = 0
    · rw [hp0, hq0, sub_zero]
    · exfalso
      rw [hp0, map_zero] at hb
      exact latticeTorus.ne_zero_of_mem_positiveRationalFunctions (ofRingHom_mem hθ hq0 hq) hb.symm
  · by_cases hq0 : q = 0
    · exfalso
      rw [hq0, map_zero] at hb
      exact latticeTorus.ne_zero_of_mem_positiveRationalFunctions (ofRingHom_mem hθ hp0 hp) hb
    · rw [charRingHom_eq_pullback i.hom hp0 hp, charRingHom_eq_pullback i.hom hq0 hq] at hb
      have e := congrArg i.inv.pullback (Subtype.ext hb)
      rw [pullback_inv_hom, pullback_inv_hom] at e
      rw [IsFractionRing.injective (AddMonoidAlgebra ℚ H₂.Λ) (torusScheme ℚ H₂.Λ).functionField
        (congrArg Subtype.val e), sub_self]

/-- The extension of `ψ^*` to function fields. -/
def fieldMap : (torusScheme ℚ H₂.Λ).functionField →+* (torusScheme ℚ H₁.Λ).functionField :=
  IsFractionRing.lift (charRingHom_injective i)

theorem fieldMap_eq (f : H₂.positiveFunctions) :
    fieldMap i f = (i.hom.pullback f : (torusScheme ℚ H₁.Λ).functionField) := by
  obtain ⟨a, b, -, hb, -, hb', h⟩ := f.2
  have hθb : charRingHom i.hom b ≠ 0 :=
    ofRingHom_ne_zero (charRingHom_mem i.hom) hb hb'
  rw [pullback_eq_div i.hom f hb hb' h]
  refine eq_div_of_mul_eq hθb ?_
  have e := congrArg (fieldMap i) h
  rwa [map_mul, fieldMap, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap] at e

theorem fieldMap_comp_symm :
    (fieldMap i).comp (fieldMap i.symm) = RingHom.id (torusScheme ℚ H₁.Λ).functionField := by
  refine IsLocalization.ringHom_ext (nonZeroDivisors (AddMonoidAlgebra ℚ H₁.Λ))
    (AddMonoidAlgebra.ringHom_ext (fun r => RingHom.congr_fun (Subsingleton.elim
      (((fieldMap i).comp (fieldMap i.symm)).comp
        ((algebraMap (AddMonoidAlgebra ℚ H₁.Λ) _).comp AddMonoidAlgebra.singleZeroRingHom))
      (((RingHom.id _).comp (algebraMap (AddMonoidAlgebra ℚ H₁.Λ) _)).comp
        AddMonoidAlgebra.singleZeroRingHom)) r) fun v => ?_)
  change fieldMap i (fieldMap i.symm ((H₁.character v : (torusScheme ℚ H₁.Λ).functionField))) =
    (H₁.character v : (torusScheme ℚ H₁.Λ).functionField)
  rw [fieldMap_eq i.symm, fieldMap_eq i]
  exact congrArg Subtype.val (pullback_inv_hom i.symm (H₁.character v))

end OfIso

end CharacterExt

/-- A term of `PositiveBirationalIso` is the same as an isomorphism of `Pos`: `ψ ↦ toPos ψ` is a
bijection from the isomorphisms `ψ` with `ψ^*, (ψ^*)⁻¹` positive onto the isomorphisms
`H₁ ≅ H₂` of the category `PositiveTorus` (an isomorphism of `Pos` extends uniquely to function
fields).
Catalogue: qt-def-positive-space. -/
theorem positiveBirationalIso_bijective_iso (H₁ H₂ : PositiveTorus) :
    Function.Bijective (fun ψ : PositiveBirationalIso H₁ H₂ =>
      (PositiveTorus.Birational.toPos.mapIso
        ((Groupoid.isoEquivHom (C := PositiveTorus.Birational) H₁ H₂).symm ψ) : H₁ ≅ H₂)) := by
  refine ⟨fun ψ ψ' e => ?_, fun (i : H₁ ≅ H₂) => ?_⟩
  · have e' := congrArg Iso.hom e
    refine PositiveBirationalIso.ext (RingEquiv.ext fun f => ?_)
    have hext : ψ.pullback.toRingHom = ψ'.pullback.toRingHom := by
      refine IsLocalization.ringHom_ext (nonZeroDivisors (AddMonoidAlgebra ℚ H₂.Λ))
        (AddMonoidAlgebra.ringHom_ext (fun r => RingHom.congr_fun (Subsingleton.elim
          ((ψ.pullback.toRingHom.comp (algebraMap (AddMonoidAlgebra ℚ H₂.Λ) _)).comp
            AddMonoidAlgebra.singleZeroRingHom)
          ((ψ'.pullback.toRingHom.comp (algebraMap (AddMonoidAlgebra ℚ H₂.Λ) _)).comp
            AddMonoidAlgebra.singleZeroRingHom)) r) fun v => ?_)
      exact congrArg Subtype.val
        (congrArg (fun φ : PositiveMap H₁ H₂ => φ.pullback (H₂.character v)) e')
    exact RingHom.congr_fun hext f
  · let σ : (torusScheme ℚ H₂.Λ).functionField ≃+* (torusScheme ℚ H₁.Λ).functionField :=
      RingEquiv.ofRingHom (CharacterExt.fieldMap i) (CharacterExt.fieldMap i.symm)
        (CharacterExt.fieldMap_comp_symm i) (CharacterExt.fieldMap_comp_symm i.symm)
    have hσ : ∀ f : H₂.positiveFunctions, σ f = (i.hom.pullback f :
        (torusScheme ℚ H₁.Λ).functionField) := CharacterExt.fieldMap_eq i
    have hσ' : ∀ f : H₁.positiveFunctions, σ.symm f = (i.inv.pullback f :
        (torusScheme ℚ H₂.Λ).functionField) := CharacterExt.fieldMap_eq i.symm
    refine ⟨⟨σ, fun f hf => ?_, fun f hf => ?_⟩, Iso.ext ?_⟩
    · rw [hσ ⟨f, hf⟩]
      exact (i.hom.pullback _).2
    · rw [hσ' ⟨f, hf⟩]
      exact (i.inv.pullback _).2
    · exact PositiveMap.ext (funext fun f => Subtype.ext (hσ f))

end PositiveSpaceSanity
