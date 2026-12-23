import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.SidePairs
import Canon.Other.Proofs.Lemmas.StateSum.ContractionCongr

/-!
# Sides of lower circles with a bundle of edges at each crossing

Putting at each crossing a bundle of edges in place of the segments gives words on both sides of
each lower circle, reversed to one another. With one edge at each crossing, the names of the
segments carried along an injection, the sum over dual bases on these pairs is the coloured term.

## Main definitions

* `Canon.CrossingCode.bundleWord`, `Canon.CrossingCode.bundlePair`: the sides.

## Main results

* `Canon.CrossingCode.colouredTerm_eq_pairsTerm`: the coloured term as a sum on pairs of sides.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon

universe w v u t

open TuraevViro (reverseEnds)
open StringNet (SidePair pairsTerm pairsWords Contracts renameEnd renameEnds Block)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {κ : Type t} {F : κ → C}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The reversed word of joined bundles. -/
theorem TuraevViro.reverseEnds_flatMap {α : Type*} (f : α → List (TangleEnd κ)) :
    ∀ L : List α, reverseEnds (L.flatMap f) = L.reverse.flatMap fun a => reverseEnds (f a)
  | [] => rfl
  | a :: L => by
    simp [TuraevViro.SphereFlattening.reverseEnds_append, reverseEnds_flatMap f L,
      List.flatMap_append]

namespace StringNet

variable [PivotalCategory C] [Preadditive C] [MonoidalPreadditive C] (k : Type w) [Field k]
  [Linear k C] [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]

/-- The sum on a numbered family of pairs is the contraction of the scalars of all their
blocks. -/
theorem pairsTerm_finRange : ∀ {m : ℕ} (P : Fin m → SidePair F) (R : List (Block F)),
    pairsTerm k ((List.finRange m).map P) R =
      pairingContraction (fun j => (P j).pairing k) (fun j => (P j).pairing_flip_bijective k)
        fun φ ψ => Block.scalarValue k
          ((List.finRange m).flatMap (fun j => (P j).blocks (φ j) (ψ j)) ++ R)
  | 0, P, R => by
    simp only [List.finRange_zero, List.map_nil, pairsTerm, pairingContraction, List.flatMap_nil,
      List.nil_append, Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul]
  | m + 1, P, R => by
    classical
    rw [List.finRange_succ, List.map_cons, List.map_map]
    simp only [pairsTerm, pairsTerm_finRange (fun j => P j.succ), pairingContraction,
      List.flatMap_cons, List.flatMap_map, Function.comp_def]
    rw [← Finset.sum_product']
    refine Finset.sum_equiv (Fin.consEquiv fun j =>
      Fin (Module.finrank k (𝟙_ C ⟶ endsObject F (P j).word))) (fun i => by simp)
      fun i _ => scalarValue_perm k ?_
    simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, ← List.append_assoc]
    exact List.perm_append_comm.append_right R

end StringNet

namespace CrossingCode

variable {g g' n : ℕ} (c : CrossingCode g g' n)

/-- The ends on one side of a lower circle when each crossing has the bundle `E p b`, where `b`
says whether it leaves. -/
def bundleWord (E : Fin n → Bool → List (TangleEnd κ)) (j : Fin g') (left : Bool) :
    List (TangleEnd κ) :=
  (bif left then (c.lower j).reverse else c.lower j).flatMap fun p =>
    E p (left == c.isPositive p)

/-- The two sides of a lower circle, with bundles whose colours are reversed to one another. -/
def bundlePair (E : Fin n → Bool → List (TangleEnd κ))
    (hE : ∀ p, (E p false).map (renameEnd F) = (reverseEnds (E p true)).map (renameEnd F))
    (j : Fin g') : SidePair F where
  word := c.bundleWord E j false
  coWord := c.bundleWord E j true
  colour_eq := by
    rw [bundleWord, bundleWord, cond_true, cond_false, TuraevViro.reverseEnds_flatMap,
      List.map_flatMap, List.map_flatMap]
    refine List.flatMap_congr fun p _ => ?_
    cases c.isPositive p
    · exact hE p
    · rw [← TuraevViro.reverseEnds_map_mapEnd F]
      exact ((congrArg reverseEnds
        ((hE p).trans (TuraevViro.reverseEnds_map_mapEnd F _).symm)).trans
          (TuraevViro.reverseEnds_reverseEnds _)).symm

variable {c} {ρ : Fin n → κ}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The side words with the segments renamed are those of bundles of one edge. -/
theorem renameEnds_sideWord (E : Fin n → Bool → List (TangleEnd κ))
    (hout : ∀ p, E p true = [(ρ p, true)])
    (hin : ∀ p, E p false = [(ρ (c.nextUpper.symm p), false)]) (j : Fin g') (left : Bool) :
    c.bundleWord E j left = renameEnds ρ (c.sideWord j left) := by
  rw [bundleWord, sideWord, renameEnds, List.map_map]
  generalize (bif left then (c.lower j).reverse else c.lower j) = L
  induction L with
  | nil => rfl
  | cons p L ih =>
    rw [List.flatMap_cons, List.map_cons, ih]
    cases hl : (left == c.isPositive p) <;> simp [hout, hin, sideEnd, hl]

variable [PivotalCategory C] [Preadditive C] [MonoidalPreadditive C] {k : Type w} [Field k]
  [Linear k C] [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]

omit [MonoidalPreadditive C] in
/-- Pairs of sides that are the renamed sides of a planar code contract. -/
theorem IsPlanar.contracts_renamed (hp : c.IsPlanar) (hρ : Function.Injective ρ)
    (P : Fin g' → SidePair F) (hw : ∀ j, (P j).word = renameEnds ρ (c.sideWord j false))
    (hco : ∀ j, (P j).coWord = renameEnds ρ (c.sideWord j true)) :
    Contracts F (pairsWords ((List.finRange g').map P)) := by
  have hW : pairsWords ((List.finRange g').map P) = c.sideWords.map (renameEnds ρ) := by
    simp [pairsWords, List.flatMap_map, sideWords, List.map_flatMap, SidePair.words, hw, hco]
  refine ⟨?_, ?_⟩
  · rw [hW, ← List.map_flatten]
    exact hp.nodup.map fun a b e =>
      Prod.ext (hρ (congrArg Prod.fst e :)) (congrArg Prod.snd e :)
  · obtain ⟨z, hz⟩ := hp.exists_evaluates
      (fun j => (0 : 𝟙_ C ⟶ endsObject (F ∘ ρ) (c.sideWord j false))) fun j => 0
    refine ⟨_, z, ?_, hz.rename⟩
    rw [hW, ← map_word_sideBlocks c (F := F ∘ ρ) (fun j => 0) fun j => 0, List.map_map,
      List.map_map]
    exact List.Perm.refl _

/-- The coloured term of a planar code is the sum on its sides with the segments renamed. -/
theorem colouredTerm_eq_pairsTerm (h : c.IsSimple) (hp : c.IsPlanar)
    (hρ : Function.Injective ρ) (hF : ∀ p, (F ∘ ρ) (c.nextUpper p) = (F ∘ ρ) p)
    (P : Fin g' → SidePair F) (hw : ∀ j, (P j).word = renameEnds ρ (c.sideWord j false))
    (hco : ∀ j, (P j).coWord = renameEnds ρ (c.sideWord j true)) :
    c.colouredTerm k hF = pairsTerm k ((List.finRange g').map P) [] := by
  have ho : ∀ j, endsObject (F ∘ ρ) (c.sideWord j false) = endsObject F (P j).word := fun j => by
    rw [hw, StringNet.endsObject_renameEnds]
  have hoc : ∀ j, endsObject (F ∘ ρ) (c.sideWord j true) = endsObject F (P j).coWord := fun j => by
    rw [hco, StringNet.endsObject_renameEnds]
  let φ := fun j => Linear.homCongr k (Iso.refl (𝟙_ C)) (eqToIso (ho j))
  let ψ := fun j => Linear.homCongr k (Iso.refl (𝟙_ C)) (eqToIso (hoc j))
  have hφ : ∀ j x, HEq (φ j x) x := fun j x => by
    simp only [φ, Linear.homCongr_apply, Iso.refl_inv, Category.id_comp, eqToIso.hom]
    exact comp_eqToHom_heq ..
  have hψ : ∀ j x, HEq (ψ j x) x := fun j x => by
    simp only [ψ, Linear.homCongr_apply, Iso.refl_inv, Category.id_comp, eqToIso.hom]
    exact comp_eqToHom_heq ..
  rw [StringNet.pairsTerm_finRange]
  refine (pairingContraction_congr (c.sidePairing k hF) (c.sidePairing_flip_bijective hF) _ _
    (Equiv.refl _) φ ψ (fun j x y => ?_) (h.scalarMap k) _ fun x y => ?_).symm
  · -- the pairings
    let x' : 𝟙_ C ⟶ endsObject F (renameEnds ρ (c.sideWord j false)) :=
      φ j x ≫ eqToHom (congrArg (endsObject F) (hw j))
    let y' : 𝟙_ C ⟶ endsObject F (reverseEnds (renameEnds ρ (c.sideWord j false))) :=
      ψ j y ≫ eqToHom ((P j).object_eq.trans (congrArg (endsObject F ∘ reverseEnds) (hw j)))
    refine Eq.trans ?_ (TuraevViro.statePairing_renameEnds F ρ k (c.sideWord j false)
      (φ' := x') (ψ' := y') ((comp_eqToHom_heq ..).trans (hφ j x))
      (((comp_eqToHom_heq ..).trans (hψ j y)).trans
        (comp_eqToHom_heq y (c.endsObject_sideWord_true hF j)).symm))
    have key : ∀ {L L' : List (TangleEnd κ)} (_ : L = L') (a : 𝟙_ C ⟶ endsObject F L)
        (a' : 𝟙_ C ⟶ endsObject F L') (b : 𝟙_ C ⟶ endsObject F (reverseEnds L))
        (b' : 𝟙_ C ⟶ endsObject F (reverseEnds L')), HEq a a' → HEq b b' →
        TuraevViro.statePairing F k L a b = TuraevViro.statePairing F k L' a' b' := by
      rintro _ _ rfl _ _ _ _ ha hb; rw [eq_of_heq ha, eq_of_heq hb]
    exact key (hw j) _ _ _ _ (comp_eqToHom_heq ..).symm
      ((comp_eqToHom_heq ..).trans (comp_eqToHom_heq ..).symm)
  · -- the scalars
    simp only [List.append_nil, IsSimple.scalarMap_apply]
    obtain ⟨z, hz⟩ := hp.exists_evaluates x y
    have hblocks : (List.finRange g').flatMap (fun j => (P j).blocks (φ j (x j)) (ψ j (y j))) =
        (c.sideBlocks x y).map (Block.rename F ρ) := by
      simp only [sideBlocks, List.map_flatMap, List.map_cons, List.map_nil, SidePair.blocks]
      refine List.flatMap_congr fun j _ => ?_
      rw [Block.rename_eq_mk _ (hco j).symm (hψ j (y j)),
        Block.rename_eq_mk _ (hw j).symm (hφ j (x j))]
    refine Eq.trans (congrArg (Block.scalarValue k) hblocks) ?_
    rw [Block.scalarValue_eq k (h.nodup_darts_sideBlocks x y) hz,
      Block.scalarValue_eq k ?_ hz.rename]
    rw [← hblocks, Block.darts, List.flatMap_def, List.map_flatMap]
    simpa [pairsWords, List.flatMap_map, SidePair.words, SidePair.blocks] using
      (hp.contracts_renamed hρ P hw hco).1

end CrossingCode

end Canon
