import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.Congr
import Canon.Other.Proofs.Lemmas.QuantumInvariant.TuraevViro.PairingSymm

/-!
# The value of a code does not see directions of lower circles

Reversing a lower circle exchanges its two sides, and the pairing of states is symmetric: a basis
and its dual basis change places, and the blocks are the same.

## Main results

* `Canon.CrossingCode.categoryValue_reverseLower`: a lower circle reversed.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.CrossingCode

section Code

variable {g g' n : ℕ} {c : CrossingCode g g' n}

/-- Reversing a lower circle leaves the code simple. -/
theorem IsSimple.reverseLower (h : c.IsSimple) (j : Fin g') : (c.reverseLower j).IsSimple := by
  have hmem : ∀ j' p, p ∈ (c.reverseLower j).lower j' ↔ p ∈ c.lower j' := fun j' p => by
    by_cases hj : j' = j
    · subst hj; simp [CrossingCode.reverseLower, CrossingCode.swap, CrossingCode.reverseUpper]
    · simp [CrossingCode.reverseLower, CrossingCode.swap, CrossingCode.reverseUpper, hj]
  refine ⟨h.nodup_upper, fun j' => ?_, h.existsUnique_upper, fun p => ?_⟩
  · by_cases hj : j' = j
    · subst hj
      simpa [CrossingCode.reverseLower, CrossingCode.swap, CrossingCode.reverseUpper]
        using h.nodup_lower j'
    · simpa [CrossingCode.reverseLower, CrossingCode.swap, CrossingCode.reverseUpper, hj]
        using h.nodup_lower j'
  · simpa only [hmem] using h.existsUnique_lower p

/-- Reversing a lower circle exchanges its sides and keeps the others. -/
theorem IsSimple.words_reverseLower (h : c.IsSimple) (j₀ j : Fin g') (left : Bool) :
    (c.reverseLower j₀).sideWord j left = c.sideWord j (left ^^ decide (j = j₀)) ∧
      (c.reverseLower j₀).crossWord j left = c.crossWord j (left ^^ decide (j = j₀)) := by
  have hmem : ∀ p ∈ c.lower j, (p ∈ c.lower j₀ ↔ j = j₀) := fun p hp =>
    ⟨fun hp₀ => (h.existsUnique_lower p).unique hp hp₀, fun e => e ▸ hp⟩
  have hpos : ∀ p ∈ c.lower j,
      (c.reverseLower j₀).isPositive p = (c.isPositive p ^^ decide (j = j₀)) := fun p hp => by
    by_cases hj : j = j₀ <;>
      simp [CrossingCode.reverseLower, CrossingCode.swap, CrossingCode.reverseUpper, hmem p hp, hj]
  have hnext : (c.reverseLower j₀).nextUpper = c.nextUpper := rfl
  have hlow : (bif left then ((c.reverseLower j₀).lower j).reverse
      else (c.reverseLower j₀).lower j) =
      bif (left ^^ decide (j = j₀)) then (c.lower j).reverse else c.lower j := by
    by_cases hj : j = j₀
    · subst hj
      cases left <;> simp [CrossingCode.reverseLower, CrossingCode.swap, CrossingCode.reverseUpper]
    · cases left <;>
        simp [CrossingCode.reverseLower, CrossingCode.swap, CrossingCode.reverseUpper, hj]
  have hin : ∀ p, p ∈ (bif (left ^^ decide (j = j₀)) then (c.lower j).reverse else c.lower j) →
      p ∈ c.lower j := fun p hp => by cases hb : (left ^^ decide (j = j₀)) <;> simp_all
  constructor
  · simp only [sideWord, hlow]
    refine List.map_congr_left fun p hp => ?_
    simp only [sideEnd, hpos p (hin p hp), hnext]
    cases left <;> cases c.isPositive p <;> cases decide (j = j₀) <;> rfl
  · simp only [crossWord, hlow]
    refine List.map_congr_left fun p hp => ?_
    simp only [crossEnd, hpos p (hin p hp)]
    cases left <;> cases c.isPositive p <;> cases decide (j = j₀) <;> rfl

end Code

universe w v u t

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] [Preadditive C] (k : Type w) [Field k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]
  {g g' n : ℕ} {c : CrossingCode g g' n} {F : Fin n → C}

/-- The states of equal words are the same. -/
def stateCast {l l' : List (TangleEnd (Fin n))} (h : l = l') :
    (𝟙_ C ⟶ endsObject F l) ≃ₗ[k] (𝟙_ C ⟶ endsObject F l') :=
  Linear.homCongr k (Iso.refl (𝟙_ C)) (eqToIso (congrArg (endsObject F) h))

omit [PivotalCategory C] [MonoidalPreadditive C] in
/-- The identification of the states of equal words is the identity. -/
theorem stateCast_heq {l l' : List (TangleEnd (Fin n))} (h : l = l')
    (x : 𝟙_ C ⟶ endsObject F l) : HEq (stateCast k h x) x := by
  subst h; simp [stateCast, Linear.homCongr_apply]

/-- The term at given colours does not change when a lower circle is reversed. -/
theorem colouredTerm_reverseLower (h : c.IsSimple) (j₀ : Fin g')
    (hF : ∀ p, F (c.nextUpper p) = F p)
    (hF₁ : ∀ p, F ((c.reverseLower j₀).nextUpper p) = F p) :
    (c.reverseLower j₀).colouredTerm k hF₁ = c.colouredTerm k hF := by
  set c₁ := c.reverseLower j₀ with hc₁
  have h₁ : c₁.IsSimple := h.reverseLower j₀
  let d := fun j => Module.finrank k (𝟙_ C ⟶ endsObject F (c.sideWord j false))
  let e := fun j => Module.finBasis k (𝟙_ C ⟶ endsObject F (c.sideWord j false))
  let e' := fun j => pairingDualBasis (c.sidePairing k hF j)
      (c.sidePairing_flip_bijective hF j) (e j)
  have hex : ∀ j, ∃ b : Module.Basis (Fin (d j)) k (𝟙_ C ⟶ endsObject F (c₁.sideWord j false)),
      ∀ i, List.Perm
        [(⟨_, pairingDualBasis (c₁.sidePairing k hF₁ j) (c₁.sidePairing_flip_bijective hF₁ j) b i⟩ :
          StringNet.Block F), ⟨_, b i⟩]
        [(⟨_, e' j i⟩ : StringNet.Block F), ⟨_, e j i⟩] := by
    intro j
    obtain ⟨hwR, hxR⟩ := h.words_reverseLower j₀ j false
    obtain ⟨hwL, hxL⟩ := h.words_reverseLower j₀ j true
    by_cases hj : j = j₀
    · simp only [hj, decide_true, Bool.false_xor, Bool.true_xor, Bool.not_true] at hwR hwL hxR hxL
      subst hj
      rw [← hc₁] at hwR hwL hxR hxL
      refine ⟨(e' j).map (stateCast k hwR.symm), fun i => ?_⟩
      have hdual : stateCast k hwL.symm (e j i) = pairingDualBasis (c₁.sidePairing k hF₁ j)
          (c₁.sidePairing_flip_bijective hF₁ j) ((e' j).map (stateCast k hwR.symm)) i := by
        refine eq_pairingDualBasis _ _ _ _ _ fun l => ?_
        have hδ := pairing_pairingDualBasis (c.sidePairing k hF j)
          (c.sidePairing_flip_bijective hF j) (e j) i l
        simp only [Module.Basis.map_apply]
        let x₀ := e j i ≫ eqToHom (endsObject_crossWord hF j false).symm
        let y₀ := e' j l ≫ eqToHom ((endsObject_crossWord hF j true).symm.trans
          (congrArg (endsObject F) (reverseEnds_crossWord c j).symm))
        rw [c.sidePairing_eq k hF j _ _ x₀ y₀ (comp_eqToHom_heq ..) (comp_eqToHom_heq ..)] at hδ
        have hR : c₁.crossWord j false = TuraevViro.reverseEnds (c.crossWord j false) := by
          rw [hxR, reverseEnds_crossWord]
        have key : ∀ (W : List (TangleEnd (Fin n))),
            TuraevViro.reverseEnds (c.crossWord j false) = W →
            ∀ (u : 𝟙_ C ⟶ endsObject F W) (v : 𝟙_ C ⟶ endsObject F (TuraevViro.reverseEnds W)),
            HEq u y₀ → HEq v x₀ → TuraevViro.statePairing F k W u v =
              TuraevViro.statePairing F k (c.crossWord j false) x₀ y₀ := by
          rintro W rfl u v hu hv
          rw [eq_of_heq hu]
          exact TuraevViro.statePairing_reverseEnds F k _ x₀ y₀ hv
        rw [c₁.sidePairing_eq k hF₁ j _ _
          (stateCast k hwR.symm (e' j l) ≫ eqToHom (endsObject_crossWord hF₁ j false).symm)
          (stateCast k hwL.symm (e j i) ≫ eqToHom ((endsObject_crossWord hF₁ j true).symm.trans
            (congrArg (endsObject F) (reverseEnds_crossWord c₁ j).symm)))
          (comp_eqToHom_heq ..) (comp_eqToHom_heq ..)]
        rw [key _ hR.symm _ _
          ((comp_eqToHom_heq ..).trans ((stateCast_heq ..).trans (comp_eqToHom_heq ..).symm))
          ((comp_eqToHom_heq ..).trans ((stateCast_heq ..).trans (comp_eqToHom_heq ..).symm))]
        refine hδ.trans ?_
        by_cases hli : l = i
        · simp [hli]
        · simp [hli, Ne.symm hli]
      rw [← hdual]
      refine List.Perm.trans ?_ (List.Perm.swap _ _ [])
      rw [StringNet.Block.ext' (B := ⟨_, stateCast k hwL.symm (e j i)⟩) (B' := ⟨_, e j i⟩) hwL
        (stateCast_heq k hwL.symm _)]
      rw [StringNet.Block.ext' (B := ⟨_, (e' j).map (stateCast k hwR.symm) i⟩)
        (B' := ⟨_, e' j i⟩) hwR (stateCast_heq k hwR.symm _)]
    · simp only [hj, decide_false, Bool.xor_false] at hwR hwL hxR hxL
      rw [← hc₁] at hwR hwL hxR hxL
      refine ⟨(e j).map (stateCast k hwR.symm), fun i => ?_⟩
      have hdual : stateCast k hwL.symm (e' j i) = pairingDualBasis (c₁.sidePairing k hF₁ j)
          (c₁.sidePairing_flip_bijective hF₁ j) ((e j).map (stateCast k hwR.symm)) i := by
        refine eq_pairingDualBasis _ _ _ _ _ fun l => ?_
        have hδ := pairing_pairingDualBasis (c.sidePairing k hF j)
          (c.sidePairing_flip_bijective hF j) (e j) l i
        simp only [Module.Basis.map_apply]
        let x₀ := e j l ≫ eqToHom (endsObject_crossWord hF j false).symm
        let y₀ := e' j i ≫ eqToHom ((endsObject_crossWord hF j true).symm.trans
          (congrArg (endsObject F) (reverseEnds_crossWord c j).symm))
        rw [c.sidePairing_eq k hF j _ _ x₀ y₀ (comp_eqToHom_heq ..) (comp_eqToHom_heq ..)] at hδ
        have key : ∀ (W : List (TangleEnd (Fin n))), c.crossWord j false = W →
            ∀ (u : 𝟙_ C ⟶ endsObject F W) (v : 𝟙_ C ⟶ endsObject F (TuraevViro.reverseEnds W)),
            HEq u x₀ → HEq v y₀ → TuraevViro.statePairing F k W u v =
              TuraevViro.statePairing F k (c.crossWord j false) x₀ y₀ := by
          rintro W rfl u v hu hv
          rw [eq_of_heq hu, eq_of_heq hv]
        rw [c₁.sidePairing_eq k hF₁ j _ _
          (stateCast k hwR.symm (e j l) ≫ eqToHom (endsObject_crossWord hF₁ j false).symm)
          (stateCast k hwL.symm (e' j i) ≫ eqToHom ((endsObject_crossWord hF₁ j true).symm.trans
            (congrArg (endsObject F) (reverseEnds_crossWord c₁ j).symm)))
          (comp_eqToHom_heq ..) (comp_eqToHom_heq ..)]
        rw [key _ hxR.symm _ _
          ((comp_eqToHom_heq ..).trans ((stateCast_heq ..).trans (comp_eqToHom_heq ..).symm))
          ((comp_eqToHom_heq ..).trans ((stateCast_heq ..).trans (comp_eqToHom_heq ..).symm))]
        exact hδ
      rw [← hdual]
      rw [StringNet.Block.ext' (B := ⟨_, stateCast k hwL.symm (e' j i)⟩) (B' := ⟨_, e' j i⟩) hwL
        (stateCast_heq k hwL.symm _)]
      rw [StringNet.Block.ext' (B := ⟨_, (e j).map (stateCast k hwR.symm) i⟩)
        (B' := ⟨_, e j i⟩) hwR (stateCast_heq k hwR.symm _)]
  choose b hb using hex
  rw [colouredTerm_eq_sum k h₁ hF₁ b, colouredTerm_eq_sum k h hF e]
  refine Finset.sum_congr rfl fun i _ => StringNet.Block.scalarValue_congr k fun z => ?_
  have hp : (c₁.sideBlocks (fun j => b j (i j)) fun j => pairingDualBasis (c₁.sidePairing k hF₁ j)
      (c₁.sidePairing_flip_bijective hF₁ j) (b j) (i j)).Perm
      (c.sideBlocks (fun j => e j (i j)) fun j => e' j (i j)) := by
    simp only [sideBlocks]
    induction List.finRange g' with
    | nil => exact .refl _
    | cons j L ih => simpa only [List.flatMap_cons] using (hb j (i j)).append ih
  exact ⟨fun hz => .similar (StringNet.Block.Similar.of_perm hp.symm) hz,
    fun hz => .similar (StringNet.Block.Similar.of_perm hp) hz⟩

/-- Reversing a lower circle does not change the value. -/
theorem categoryValue_reverseLower {ι : Type t} [Fintype ι] (J : ι → C) (h : c.IsSimple)
    (j₀ : Fin g') : (c.reverseLower j₀).categoryValue k J = c.categoryValue k J := by
  rw [h.categoryValue_eq k J, (h.reverseLower j₀).categoryValue_eq k J]
  exact Finset.sum_congr rfl fun col _ => congrArg₂ (· * ·) rfl
    (colouredTerm_reverseLower k h j₀ (h.segmentColour_nextUpper J col) _)

end Canon.CrossingCode
