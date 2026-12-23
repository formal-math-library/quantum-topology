import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.Value
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.StateMapInverse.BlockLinear
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Value.Unique
import Canon.Other.Proofs.Lemmas.StateSum.PairingContraction

/-!
# The term of a colouring in any bases

The scalar of blocks without repeated half-edges is linear in each vector, so the term of a
colouring is the contraction of any evaluation of its blocks in any bases.

## Main results

* `Canon.CrossingCode.colouredTerm_eq_sum`: the term computed in given bases;
* `Canon.CrossingCode.colouredTerm_eq_sum_of_evaluates`: the same from given values of the blocks.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon

universe w v u w' t

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] [Preadditive C] (k : Type w) [Field k] [Linear k C]

namespace StringNet.Block

variable {κ : Type w'} {F : κ → C} [HasScalarEnd_o k (𝟙_ C)]

/-- Collections with the same values have the same scalar. -/
theorem scalarValue_congr {κ' : Type t} {F' : κ' → C} {S : List (Block F)} {T : List (Block F')}
    (h : ∀ z, Evaluates S z ↔ Evaluates T z) : scalarValue k S = scalarValue k T := by
  classical
  have key : ∀ P Q : End (𝟙_ C) → Prop, P = Q →
      (if h : ∃ z, P z then endScalar k h.choose else 0) =
        if h : ∃ z, Q z then endScalar k h.choose else 0 := by
    rintro P _ rfl
    rfl
  exact key _ _ (funext fun z => propext (h z))

/-- The scalar of a collection that contracts. -/
theorem scalarValue_eq [IsSpherical C] {S : List (Block F)} {z : End (𝟙_ C)}
    (hn : (darts S).Nodup) (h : Evaluates S z) : scalarValue k S = endScalar k z := by
  rw [scalarValue, dif_pos ⟨z, h⟩]
  exact congrArg _ (Evaluates.unique hn (Exists.choose_spec ⟨z, h⟩) h)

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The scalar is linear in the vector of each block. -/
theorem scalarValue_linear_comb [IsSpherical C] (L M : List (Block F)) (w : List (TangleEnd κ))
    (hn : ∀ χ, (darts (L ++ ⟨w, χ⟩ :: M)).Nodup) (a b : k)
    (χ χ' : 𝟙_ C ⟶ endsObject F w) :
    scalarValue k (L ++ ⟨w, a • χ + b • χ'⟩ :: M) =
      a * scalarValue k (L ++ ⟨w, χ⟩ :: M) + b * scalarValue k (L ++ ⟨w, χ'⟩ :: M) := by
  by_cases h : ∃ χ₀ z, Evaluates (L ++ ⟨w, χ₀⟩ :: M) z
  · obtain ⟨χ₀, z, hz⟩ := h
    obtain ⟨v, hv⟩ := hz.exists_linear (k := k) L M w χ₀ rfl
    simp only [scalarValue_eq k (hn _) (hv _), map_add, map_smul]
    exact (endScalar_add _ _).trans (congrArg₂ (· + ·) (endScalar_smul _ _) (endScalar_smul _ _))
  · have h0 : ∀ χ₀, scalarValue k (L ++ ⟨w, χ₀⟩ :: M) = 0 := fun χ₀ =>
      dif_neg fun ⟨z, hz⟩ => h ⟨χ₀, z, hz⟩
    simp [h0]

end StringNet.Block

namespace CrossingCode

open StringNet.Block

variable {g g' n : ℕ} {c : CrossingCode g g' n} {F : Fin n → C}

omit [PivotalCategory C] [Preadditive C] in
/-- The blocks of a simple code have no repeated half-edge. -/
theorem IsSimple.nodup_darts_sideBlocks (h : c.IsSimple)
    (φ : ∀ j, 𝟙_ C ⟶ endsObject F (c.sideWord j false))
    (ψ : ∀ j, 𝟙_ C ⟶ endsObject F (c.sideWord j true)) :
    (StringNet.Block.darts (c.sideBlocks φ ψ)).Nodup := by
  have : StringNet.Block.darts (c.sideBlocks φ ψ) = c.sideWords.flatten := by
    rw [← c.map_word_sideBlocks φ ψ, StringNet.Block.darts, List.flatMap_def]
  rw [this]
  exact h.nodup_flatten_sideWords

omit [PivotalCategory C] [Preadditive C] in
/-- The blocks split at one lower circle. -/
theorem exists_sideBlocks_update (φ : ∀ j, 𝟙_ C ⟶ endsObject F (c.sideWord j false))
    (ψ : ∀ j, 𝟙_ C ⟶ endsObject F (c.sideWord j true)) (j : Fin g') :
    ∃ L M : List (StringNet.Block F),
      (∀ χ, c.sideBlocks (Function.update φ j χ) ψ =
        (L ++ [⟨_, ψ j⟩]) ++ ⟨_, χ⟩ :: M) ∧
      ∀ χ, c.sideBlocks φ (Function.update ψ j χ) = L ++ ⟨_, χ⟩ :: (⟨_, φ j⟩ :: M) := by
  obtain ⟨A, B, hAB⟩ := List.append_of_mem (List.mem_finRange j)
  have hne : j ∉ A ∧ j ∉ B := by
    have hn := List.nodup_finRange g'
    rw [hAB, List.nodup_append] at hn
    exact ⟨fun hA => hn.2.2 j hA j List.mem_cons_self rfl, (List.nodup_cons.1 hn.2.1).1⟩
  let blocks := fun i => ([⟨_, ψ i⟩, ⟨_, φ i⟩] : List (StringNet.Block F))
  refine ⟨A.flatMap blocks, B.flatMap blocks, fun χ => ?_, fun χ => ?_⟩ <;>
    simp only [sideBlocks, hAB, List.flatMap_append, List.flatMap_cons, blocks,
      Function.update_self, List.append_assoc, List.cons_append, List.nil_append] <;>
    refine congrArg₂ (· ++ ·) (List.flatMap_congr fun i hi => ?_)
      (congrArg _ (congrArg _ (List.flatMap_congr fun i hi => ?_))) <;>
    rw [Function.update_of_ne (fun e : i = j => by simp_all)]

variable [MonoidalPreadditive C] [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]

/-- The scalar of the blocks is linear in each vector on the right. -/
theorem IsSimple.scalarValue_linear_comb_right (h : c.IsSimple)
    (φ : ∀ j, 𝟙_ C ⟶ endsObject F (c.sideWord j false))
    (ψ : ∀ j, 𝟙_ C ⟶ endsObject F (c.sideWord j true)) (j : Fin g') (a b : k)
    (χ χ' : 𝟙_ C ⟶ endsObject F (c.sideWord j false)) :
    scalarValue k (c.sideBlocks (Function.update φ j (a • χ + b • χ')) ψ) =
      a * scalarValue k (c.sideBlocks (Function.update φ j χ) ψ) +
        b * scalarValue k (c.sideBlocks (Function.update φ j χ') ψ) := by
  obtain ⟨L, M, h₁, -⟩ := exists_sideBlocks_update φ ψ j
  simp only [h₁]
  exact scalarValue_linear_comb k _ _ _ (fun χ => h₁ χ ▸ h.nodup_darts_sideBlocks _ _) a b χ χ'

/-- The scalar of the blocks is linear in each vector on the left. -/
theorem IsSimple.scalarValue_linear_comb_left (h : c.IsSimple)
    (φ : ∀ j, 𝟙_ C ⟶ endsObject F (c.sideWord j false))
    (ψ : ∀ j, 𝟙_ C ⟶ endsObject F (c.sideWord j true)) (j : Fin g') (a b : k)
    (χ χ' : 𝟙_ C ⟶ endsObject F (c.sideWord j true)) :
    scalarValue k (c.sideBlocks φ (Function.update ψ j (a • χ + b • χ'))) =
      a * scalarValue k (c.sideBlocks φ (Function.update ψ j χ)) +
        b * scalarValue k (c.sideBlocks φ (Function.update ψ j χ')) := by
  obtain ⟨L, M, -, h₂⟩ := exists_sideBlocks_update φ ψ j
  simp only [h₂]
  exact scalarValue_linear_comb k _ _ _ (fun χ => h₂ χ ▸ h.nodup_darts_sideBlocks _ _) a b χ χ'

/-- The scalar of the blocks as a multilinear function of their vectors. -/
def IsSimple.scalarMap (h : c.IsSimple) :
    MultilinearMap k (fun j => 𝟙_ C ⟶ endsObject F (c.sideWord j false))
      (MultilinearMap k (fun j => 𝟙_ C ⟶ endsObject F (c.sideWord j true)) k) where
  toFun φ :=
    { toFun := fun ψ => scalarValue k (c.sideBlocks φ ψ)
      map_update_add' := fun {d} ψ j χ χ' => by
        obtain rfl : d = fun a b => instDecidableEqFin g' a b := Subsingleton.elim _ _
        have := h.scalarValue_linear_comb_left k φ ψ j 1 1 χ χ'
        simpa only [one_smul, one_mul] using this
      map_update_smul' := fun {d} ψ j a χ => by
        obtain rfl : d = fun a b => instDecidableEqFin g' a b := Subsingleton.elim _ _
        have := h.scalarValue_linear_comb_left k φ ψ j a 0 χ χ
        simpa only [zero_smul, zero_mul, add_zero, smul_eq_mul] using this }
  map_update_add' := fun {d} φ j χ χ' => MultilinearMap.ext fun ψ => by
    obtain rfl : d = fun a b => instDecidableEqFin g' a b := Subsingleton.elim _ _
    have := h.scalarValue_linear_comb_right k φ ψ j 1 1 χ χ'
    simp only [one_smul, one_mul] at this
    exact this
  map_update_smul' := fun {d} φ j a χ => MultilinearMap.ext fun ψ => by
    obtain rfl : d = fun a b => instDecidableEqFin g' a b := Subsingleton.elim _ _
    have := h.scalarValue_linear_comb_right k φ ψ j a 0 χ χ
    simp only [zero_smul, zero_mul, add_zero] at this
    exact this

/-- The multilinear function gives the scalar. -/
theorem IsSimple.scalarMap_apply (h : c.IsSimple)
    (φ : ∀ j, 𝟙_ C ⟶ endsObject F (c.sideWord j false))
    (ψ : ∀ j, 𝟙_ C ⟶ endsObject F (c.sideWord j true)) :
    h.scalarMap k φ ψ = scalarValue k (c.sideBlocks φ ψ) :=
  rfl

/-- The term of a colouring may be computed in any bases. -/
theorem colouredTerm_eq_sum (h : c.IsSimple) (hF : ∀ p, F (c.nextUpper p) = F p)
    {m : Fin g' → Type t} [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
    (b : ∀ j, Module.Basis (m j) k (𝟙_ C ⟶ endsObject F (c.sideWord j false))) :
    c.colouredTerm k hF = ∑ i : ∀ j, m j, scalarValue k (c.sideBlocks (fun j => b j (i j))
      fun j => pairingDualBasis (c.sidePairing k hF j) (c.sidePairing_flip_bijective hF j)
        (b j) (i j)) :=
  (pairingContraction_eq_sum (c.sidePairing k hF) (c.sidePairing_flip_bijective hF)
    (h.scalarMap k) b).trans (Finset.sum_congr (by ext; simp) fun _ _ => rfl)

/-- The term from given values of the blocks, in any bases. -/
theorem colouredTerm_eq_sum_of_evaluates (h : c.IsSimple) (hF : ∀ p, F (c.nextUpper p) = F p)
    {G : (∀ j, 𝟙_ C ⟶ endsObject F (c.sideWord j false)) →
      (∀ j, 𝟙_ C ⟶ endsObject F (c.sideWord j true)) → k}
    (hG : ∀ φ ψ, ∃ z, StringNet.Block.Evaluates (c.sideBlocks φ ψ) z ∧ endScalar k z = G φ ψ)
    {m : Fin g' → Type t} [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
    (b : ∀ j, Module.Basis (m j) k (𝟙_ C ⟶ endsObject F (c.sideWord j false))) :
    c.colouredTerm k hF = ∑ i : ∀ j, m j, G (fun j => b j (i j))
      fun j => pairingDualBasis (c.sidePairing k hF j) (c.sidePairing_flip_bijective hF j)
        (b j) (i j) := by
  rw [colouredTerm_eq_sum k h hF b]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨z, hz, e⟩ := hG (fun j => b j (i j)) fun j =>
    pairingDualBasis (c.sidePairing k hF j) (c.sidePairing_flip_bijective hF j) (b j) (i j)
  rw [scalarValue_eq k (h.nodup_darts_sideBlocks _ _) hz, e]

end CrossingCode

end Canon
