import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.Term
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.StateMapInverse.Fills
import Canon.Other.Proofs.Lemmas.QuantumInvariant.TuraevViro.PairingSymm
import Canon.Other.Proofs.Lemmas.StateSum.PairingTransfer

/-!
# Sums over dual bases on pairs of sides

A pair of sides is two words that are reversed to one another up to the names of their edges, so
their vectors pair. Blocks on pairs of sides, with vectors running over dual bases, and further
fixed blocks contract to a scalar. Inside this sum a linear map on one member of a pair may be
exchanged for its adjoint on the other member.

## Main definitions

* `Canon.StringNet.SidePair`: a pair of sides, with `Canon.StringNet.SidePair.pairing`;
* `Canon.StringNet.pairsTerm`: the sum over dual bases;
* `Canon.StringNet.Contracts`: some blocks with given words have a value.

## Main results

* `Canon.StringNet.pairsTerm_transfer`: the exchange;
* `Canon.StringNet.pairsTerm_cons_swap`: the members of a pair may be exchanged.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.StringNet

universe w v u t r

open TuraevViro (reverseEnds statePairing)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {κ : Type t} {F : κ → C}

/-- Words with the same colours and directions stand for the same object. -/
theorem endsObject_eq_of_colours {l l' : List (TangleEnd κ)}
    (h : l.map (renameEnd F) = l'.map (renameEnd F)) : endsObject F l = endsObject F l' := by
  exact ((endsObject_renameEnds id F l).symm.trans (congrArg (endsObject id) h)).trans
    (endsObject_renameEnds id F l')

/-- Padding only sees the colours and directions of the ends. -/
theorem padEnds_congr_colours {l l' r r' s s' x x' : List (TangleEnd κ)}
    (hl : l.map (renameEnd F) = l'.map (renameEnd F))
    (hr : r.map (renameEnd F) = r'.map (renameEnd F))
    (hs : s.map (renameEnd F) = s'.map (renameEnd F))
    (hx : x.map (renameEnd F) = x'.map (renameEnd F))
    {f : endsObject F s ⟶ endsObject F x} {f' : endsObject F s' ⟶ endsObject F x'}
    (hf : HEq f f') : HEq (padEnds F l r f) (padEnds F l' r' f') := by
  have hid : ∀ a, endObject id (renameEnd F a) = endObject F a := fun _ => rfl
  have ho := endsObject_relabel (F' := id) (g := renameEnd F) hid
  let f₀ : endsObject id (s.map (renameEnd F)) ⟶ endsObject id (x.map (renameEnd F)) :=
    eqToHom (ho s) ≫ f ≫ eqToHom (ho x).symm
  let f₀' : endsObject id (s'.map (renameEnd F)) ⟶ endsObject id (x'.map (renameEnd F)) :=
    eqToHom (ho s') ≫ f' ≫ eqToHom (ho x').symm
  have h₁ : HEq f₀ f := (eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)
  have h₂ : HEq f₀' f' := (eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)
  refine (padEnds_relabel hid l r (φ := f₀) h₁).symm.trans ?_
  exact (SlicedNet.padEnds_congr hl hr hs hx (h₁.trans (hf.trans h₂.symm))).trans
    (padEnds_relabel hid l' r' (φ := f₀') h₂)

/-- A pair of sides: two words, the second the reversed first up to the names of the edges. -/
structure SidePair (F : κ → C) where
  /-- The word of the one side. -/
  word : List (TangleEnd κ)
  /-- The word of the other side. -/
  coWord : List (TangleEnd κ)
  /-- The colours and directions are those of the reversed word. -/
  colour_eq : coWord.map (renameEnd F) = (reverseEnds word).map (renameEnd F)

namespace SidePair

/-- The object of the second word is that of the reversed first. -/
theorem object_eq (P : SidePair F) :
    endsObject F P.coWord = endsObject F (reverseEnds P.word) :=
  endsObject_eq_of_colours P.colour_eq

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The two sides of a pair are equally long. -/
theorem length_coWord (P : SidePair F) : P.coWord.length = P.word.length := by
  simpa [TuraevViro.reverseEnds_eq] using congrArg List.length P.colour_eq

/-- The same pair with the sides exchanged. -/
def swap (P : SidePair F) : SidePair F where
  word := P.coWord
  coWord := P.word
  colour_eq := by
    rw [← TuraevViro.reverseEnds_map_mapEnd, P.colour_eq, TuraevViro.reverseEnds_map_mapEnd,
      TuraevViro.reverseEnds_reverseEnds]

/-- The words of the two sides. -/
def words (P : SidePair F) : List (List (TangleEnd κ)) := [P.coWord, P.word]

/-- The blocks of the two sides. -/
def blocks (P : SidePair F) (φ : 𝟙_ C ⟶ endsObject F P.word)
    (ψ : 𝟙_ C ⟶ endsObject F P.coWord) : List (Block F) :=
  [⟨P.coWord, ψ⟩, ⟨P.word, φ⟩]

variable [PivotalCategory C] [Preadditive C] [MonoidalPreadditive C] (k : Type w) [Field k]
  [Linear k C] [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]

/-- The pairing of the vectors on the two sides. -/
def pairing (P : SidePair F) :
    (𝟙_ C ⟶ endsObject F P.word) →ₗ[k] (𝟙_ C ⟶ endsObject F P.coWord) →ₗ[k] k :=
  (statePairing F k P.word).compl₂ (Linear.rightComp k (𝟙_ C) (eqToHom P.object_eq))

/-- The pairing of the sides is non-degenerate. -/
theorem pairing_flip_bijective (P : SidePair F) : Function.Bijective (P.pairing k).flip :=
  (TuraevViro.statePairing_flip_bijective F k _).comp
    ⟨fun _ _ h => (cancel_mono (eqToHom P.object_eq)).1 h,
      fun f => ⟨f ≫ eqToHom P.object_eq.symm, by simp⟩⟩

/-- The pairing is that of the colours. -/
theorem pairing_eq_of_map_word (P : SidePair F) {L : List (TangleEnd C)}
    (hL : P.word.map (renameEnd F) = L) {φ : 𝟙_ C ⟶ endsObject F P.word}
    {φ' : 𝟙_ C ⟶ endsObject id L} (hφ : HEq φ' φ) {ψ : 𝟙_ C ⟶ endsObject F P.coWord}
    {ψ' : 𝟙_ C ⟶ endsObject id (reverseEnds L)} (hψ : HEq ψ' ψ) :
    P.pairing k φ ψ = statePairing id k L φ' ψ' := by
  subst hL
  exact (TuraevViro.statePairing_renameEnds id F k P.word hφ
    (hψ.trans (comp_eqToHom_heq ψ P.object_eq).symm)).symm

/-- The pairing of the exchanged pair takes the vectors in the other order. -/
theorem pairing_swap (P : SidePair F) (φ : 𝟙_ C ⟶ endsObject F P.word)
    (ψ : 𝟙_ C ⟶ endsObject F P.coWord) : P.swap.pairing k ψ φ = P.pairing k φ ψ := by
  have hid : ∀ a, endObject id (renameEnd F a) = endObject F a := fun _ => rfl
  have ho := endsObject_relabel (F' := id) (g := renameEnd F) hid
  let L := P.word.map (renameEnd F)
  have hco : P.coWord.map (renameEnd F) = reverseEnds L := by
    rw [P.colour_eq, TuraevViro.reverseEnds_map_mapEnd]
  let φ' : 𝟙_ C ⟶ endsObject id L := φ ≫ eqToHom (ho _).symm
  let ψ' : 𝟙_ C ⟶ endsObject id (reverseEnds L) :=
    ψ ≫ eqToHom ((ho _).symm.trans (congrArg (endsObject id) hco))
  let φ'' : 𝟙_ C ⟶ endsObject id (reverseEnds (reverseEnds L)) :=
    φ' ≫ eqToHom (by rw [TuraevViro.reverseEnds_reverseEnds])
  have hφ : HEq φ'' φ' := comp_eqToHom_heq ..
  rw [P.pairing_eq_of_map_word k (L := L) rfl (φ' := φ') (comp_eqToHom_heq ..) (ψ' := ψ')
    (comp_eqToHom_heq ..), ← TuraevViro.statePairing_reverseEnds id k L φ' ψ' hφ]
  exact P.swap.pairing_eq_of_map_word k hco (comp_eqToHom_heq ..)
    (hφ.trans (comp_eqToHom_heq ..))

end SidePair

/-- The words of a list of pairs. -/
def pairsWords (Q : List (SidePair F)) : List (List (TangleEnd κ)) :=
  Q.flatMap SidePair.words

/-- Blocks with permuted words may be put in the order of the words. -/
theorem exists_perm_map_word : ∀ {W : List (List (TangleEnd κ))} {S : List (Block F)},
    (S.map Block.word).Perm W → ∃ S' : List (Block F), S'.Perm S ∧ S'.map Block.word = W
  | [], S, h => ⟨[], by simpa using (List.map_eq_nil_iff.1 h.eq_nil).symm, rfl⟩
  | w :: W, S, h => by
    obtain ⟨B, hB, rfl⟩ := List.mem_map.1 (h.mem_iff.2 List.mem_cons_self)
    obtain ⟨X, Y, rfl⟩ := List.append_of_mem hB
    obtain ⟨S', h₁, h₂⟩ := exists_perm_map_word (W := W) (S := X ++ Y) ((List.perm_cons B.word).1
      (((List.perm_middle.map Block.word).symm).trans h))
    exact ⟨B :: S', (h₁.cons B).trans List.perm_middle.symm, by simp [h₂]⟩

/-- The half-edges of blocks with permuted words. -/
theorem darts_perm_of_map_word {S : List (Block F)} {W : List (List (TangleEnd κ))}
    (h : (S.map Block.word).Perm W) : (Block.darts S).Perm W.flatten := by
  rw [Block.darts, List.flatMap_def]
  exact h.flatten

variable [PivotalCategory C]

/-- Some blocks with these words contract to a scalar and no half-edge occurs twice. -/
def Contracts (F : κ → C) (W : List (List (TangleEnd κ))) : Prop :=
  W.flatten.Nodup ∧ ∃ (S : List (Block F)) (z : End (𝟙_ C)),
    (S.map Block.word).Perm W ∧ Block.Evaluates S z

/-- Blocks with contracting words have no repeated half-edge. -/
theorem Contracts.nodup_darts {W : List (List (TangleEnd κ))}
    (h : Contracts F W) {S : List (Block F)} (hS : (S.map Block.word).Perm W) :
    (Block.darts S).Nodup :=
  (darts_perm_of_map_word hS).nodup_iff.2 h.1

variable [Preadditive C] [MonoidalPreadditive C] (k : Type w) [Field k]
  [Linear k C] [MonoidalLinear k C]

include k in
/-- Whether blocks contract only depends on their words. -/
theorem exists_evaluates_of_map_word : ∀ (L : List (Block F)) {S S' : List (Block F)}
    {z : End (𝟙_ C)}, Block.Evaluates (L ++ S) z → S'.map Block.word = S.map Block.word →
      ∃ z', Block.Evaluates (L ++ S') z'
  | L, [], [], z, h, _ => ⟨z, h⟩
  | L, [], _ :: _, _, _, e => by simp at e
  | L, _ :: _, [], _, _, e => by simp at e
  | L, ⟨x, χ⟩ :: S, ⟨y, χ'⟩ :: S', _, h, e => by
    injection e with hy he
    obtain rfl : y = x := hy
    obtain ⟨v, hv⟩ := h.exists_linear (k := k) L S y χ rfl
    obtain ⟨z', hz'⟩ := exists_evaluates_of_map_word (L ++ [⟨y, χ'⟩]) (S := S) (S' := S')
      (z := v χ') (by simpa using hv χ') he
    exact ⟨z', by simpa using hz'⟩

include k in
/-- Blocks with contracting words contract, whatever their vectors. -/
theorem Contracts.exists_evaluates {W : List (List (TangleEnd κ))} (h : Contracts F W)
    {S : List (Block F)}
    (hS : (S.map Block.word).Perm W) : ∃ z, Block.Evaluates S z := by
  obtain ⟨-, S₀, z, hS₀, hz⟩ := h
  obtain ⟨S', h₁, h₂⟩ := exists_perm_map_word (S := S₀) (hS₀.trans hS.symm)
  obtain ⟨z', hz'⟩ := exists_evaluates_of_map_word k [] (S := S') (S' := S)
    (Block.Evaluates.similar (.of_perm h₁) hz) h₂.symm
  exact ⟨z', hz'⟩

variable [IsFiniteSemisimpleSpherical k C]

/-- Blocks in another order have the same scalar. -/
theorem scalarValue_perm {S T : List (Block F)} (h : S.Perm T) :
    Block.scalarValue k S = Block.scalarValue k T :=
  Block.scalarValue_congr k fun _ =>
    ⟨fun e => .similar (.of_perm h.symm) e, fun e => .similar (.of_perm h) e⟩

/-- A filling collection has the scalar of the block it fills. -/
theorem scalarValue_of_fills {A S : List (Block F)} {B : Block F} (hf : Block.Fills S B)
    (hc : Contracts F ((A ++ [B]).map Block.word)) (hn : (Block.darts (A ++ S)).Nodup) :
    Block.scalarValue k (A ++ S) = Block.scalarValue k (A ++ [B]) := by
  obtain ⟨z, hz⟩ := hc.exists_evaluates k (List.Perm.refl _)
  rw [Block.scalarValue_eq k hn (hf A z hz),
    Block.scalarValue_eq k (hc.nodup_darts (List.Perm.refl _)) hz]

/-- The scalar of blocks on pairs of sides and of the blocks `R`, summed over dual bases of the
pairs. -/
def pairsTerm : List (SidePair F) → List (Block F) → k
  | [], R => Block.scalarValue k R
  | P :: Q, R => ∑ i, pairsTerm Q (P.blocks (Module.finBasis k (𝟙_ C ⟶ endsObject F P.word) i)
      (pairingDualBasis (P.pairing k) (P.pairing_flip_bijective k)
        (Module.finBasis k (𝟙_ C ⟶ endsObject F P.word)) i) ++ R)

variable {k}

/-- Further blocks that always give a combination of scalars give that combination of sums. -/
theorem pairsTerm_congr_sum {ν : Type r} [Fintype ν] {Q : List (SidePair F)}
    {R : List (Block F)} {R' : ν → List (Block F)} {a : ν → k}
    (h : ∀ A : List (Block F), (A.map Block.word).Perm (pairsWords Q) →
      Block.scalarValue k (A ++ R) = ∑ i, a i * Block.scalarValue k (A ++ R' i)) :
    pairsTerm k Q R = ∑ i, a i * pairsTerm k Q (R' i) := by
  induction Q generalizing R R' with
  | nil => exact h [] (List.Perm.refl _)
  | cons P Q ih =>
    simp only [pairsTerm, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ih fun A hA => ?_
    simp only [← List.append_assoc]
    refine h _ ?_
    rw [List.map_append]
    exact List.perm_append_comm.trans (hA.append_left P.words)

/-- Further blocks with the same scalars give the same sum. -/
theorem pairsTerm_congr {Q : List (SidePair F)} {R R' : List (Block F)}
    (h : ∀ A : List (Block F), (A.map Block.word).Perm (pairsWords Q) →
      Block.scalarValue k (A ++ R) = Block.scalarValue k (A ++ R')) :
    pairsTerm k Q R = pairsTerm k Q R' := by
  simpa using pairsTerm_congr_sum (k := k) (ν := Unit) (a := fun _ => 1) (R' := fun _ => R')
    fun A hA => by simpa using h A hA

/-- The sum does not see the order of the pairs. -/
theorem pairsTerm_perm {Q Q' : List (SidePair F)} (h : Q.Perm Q') (R : List (Block F)) :
    pairsTerm k Q R = pairsTerm k Q' R := by
  induction h generalizing R with
  | nil => rfl
  | cons P _ ih => exact Finset.sum_congr rfl fun i _ => ih _
  | trans _ _ ih₁ ih₂ => exact (ih₁ R).trans (ih₂ R)
  | swap P P' Q =>
    simp only [pairsTerm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
      pairsTerm_congr fun A _ => scalarValue_perm k (List.Perm.append_left A ?_)
    simp only [← List.append_assoc]
    exact List.perm_append_comm.append_right R

/-- The sum is linear in the vector of a further block. -/
theorem pairsTerm_linear_comb {Q : List (SidePair F)} (L M : List (Block F))
    (x : List (TangleEnd κ))
    (hn : (pairsWords Q ++ (L.map Block.word ++ x :: M.map Block.word)).flatten.Nodup) (a b : k)
    (χ χ' : 𝟙_ C ⟶ endsObject F x) :
    pairsTerm k Q (L ++ ⟨x, a • χ + b • χ'⟩ :: M) =
      a * pairsTerm k Q (L ++ ⟨x, χ⟩ :: M) + b * pairsTerm k Q (L ++ ⟨x, χ'⟩ :: M) := by
  have h := pairsTerm_congr_sum (k := k) (Q := Q) (R := L ++ ⟨x, a • χ + b • χ'⟩ :: M)
    (ν := Fin 2) (R' := ![L ++ ⟨x, χ⟩ :: M, L ++ ⟨x, χ'⟩ :: M]) (a := ![a, b]) fun A hA => by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ← List.append_assoc]
      exact Block.scalarValue_linear_comb k _ _ _ (fun χ => (darts_perm_of_map_word (by
        simpa using hA.append_right (L.map Block.word ++ x :: M.map Block.word))).nodup_iff.2 hn)
        a b χ χ'
  simpa using h

/-- The sum as a function of the vectors of one more pair of blocks. -/
def pairsTermMap (Q : List (SidePair F)) (y x : List (TangleEnd κ)) (M : List (Block F))
    (hn : (pairsWords Q ++ (y :: x :: M.map Block.word)).flatten.Nodup) :
    (𝟙_ C ⟶ endsObject F x) →ₗ[k] (𝟙_ C ⟶ endsObject F y) →ₗ[k] k :=
  LinearMap.mk₂ k (fun φ ψ => pairsTerm k Q (⟨y, ψ⟩ :: ⟨x, φ⟩ :: M))
    (fun φ φ' ψ => by
      simpa using pairsTerm_linear_comb (k := k) [⟨y, ψ⟩] M x (by simpa using hn) 1 1 φ φ')
    (fun a φ ψ => by
      simpa using pairsTerm_linear_comb (k := k) [⟨y, ψ⟩] M x (by simpa using hn) a 0 φ φ)
    (fun φ ψ ψ' => by
      simpa using pairsTerm_linear_comb (k := k) [] (⟨x, φ⟩ :: M) y (by simpa using hn) 1 1 ψ ψ')
    (fun a φ ψ => by
      simpa using pairsTerm_linear_comb (k := k) [] (⟨x, φ⟩ :: M) y (by simpa using hn) a 0 ψ ψ)

/-- A linear map on one member of the first pair may be exchanged for its adjoint on the
other. -/
theorem pairsTerm_transfer (P P' : SidePair F)
    (T : (𝟙_ C ⟶ endsObject F P.word) →ₗ[k] (𝟙_ C ⟶ endsObject F P'.word))
    (S : (𝟙_ C ⟶ endsObject F P'.coWord) →ₗ[k] (𝟙_ C ⟶ endsObject F P.coWord))
    (hTS : ∀ φ ψ, P.pairing k φ (S ψ) = P'.pairing k (T φ) ψ)
    {Q : List (SidePair F)} {R R' M : List (Block F)}
    (hn : (pairsWords Q ++ (P.coWord :: P'.word :: M.map Block.word)).flatten.Nodup)
    (h₁ : ∀ A φ ψ, (A.map Block.word).Perm (pairsWords Q) →
      Block.scalarValue k (A ++ (P.blocks φ ψ ++ R)) =
        Block.scalarValue k (A ++ (⟨P.coWord, ψ⟩ :: ⟨P'.word, T φ⟩ :: M)))
    (h₂ : ∀ A φ ψ, (A.map Block.word).Perm (pairsWords Q) →
      Block.scalarValue k (A ++ (P'.blocks φ ψ ++ R')) =
        Block.scalarValue k (A ++ (⟨P.coWord, S ψ⟩ :: ⟨P'.word, φ⟩ :: M))) :
    pairsTerm k (P :: Q) R = pairsTerm k (P' :: Q) R' := by
  classical
  refine (Finset.sum_congr rfl fun i _ => pairsTerm_congr fun A hA => h₁ A _ _ hA).trans
    ((sum_pairingDualBasis_adjoint (P.pairing k) (P.pairing_flip_bijective k) (P'.pairing k)
      (P'.pairing_flip_bijective k) T S hTS (pairsTermMap Q P.coWord P'.word M hn)
      (Module.finBasis k (𝟙_ C ⟶ endsObject F P.word))
      (Module.finBasis k (𝟙_ C ⟶ endsObject F P'.word))).trans ?_)
  exact Finset.sum_congr rfl fun i _ => (pairsTerm_congr fun A hA => h₂ A _ _ hA).symm

/-- The members of the first pair may be exchanged. -/
theorem pairsTerm_cons_swap (P : SidePair F) {Q : List (SidePair F)} {R : List (Block F)}
    (hn : (pairsWords (P :: Q) ++ R.map Block.word).flatten.Nodup) :
    pairsTerm k (P.swap :: Q) R = pairsTerm k (P :: Q) R := by
  classical
  have hn' : (pairsWords Q ++ (P.coWord :: P.word :: R.map Block.word)).flatten.Nodup := by
    refine (List.Perm.flatten ?_).nodup_iff.1 hn
    simpa [pairsWords, SidePair.words] using
      (List.perm_append_comm (l₁ := P.words) (l₂ := pairsWords Q)).append_right (R.map Block.word)
  set e := Module.finBasis k (𝟙_ C ⟶ endsObject F P.coWord)
  set d := pairingDualBasis (P.swap.pairing k) (P.swap.pairing_flip_bijective k) e
  have hd : ∀ j, pairingDualBasis (P.pairing k) (P.pairing_flip_bijective k) d j = e j := fun j =>
    (eq_pairingDualBasis _ _ d j (e j) fun i => (P.pairing_swap k (d i) (e j)).symm.trans
      ((pairing_pairingDualBasis _ _ e j i).trans (by simp [eq_comm]))).symm
  have hb := sum_pairingDualBasis_adjoint (P.pairing k) (P.pairing_flip_bijective k) (P.pairing k)
    (P.pairing_flip_bijective k) LinearMap.id LinearMap.id (fun _ _ => rfl)
    (pairsTermMap Q P.coWord P.word R hn') (Module.finBasis k (𝟙_ C ⟶ endsObject F P.word)) d
  refine (Finset.sum_congr rfl fun j _ => ?_).trans hb.symm
  simp only [LinearMap.id_apply, pairsTermMap, LinearMap.mk₂_apply, hd j]
  exact pairsTerm_congr fun A _ => scalarValue_perm k
    (List.Perm.append_left A (List.Perm.swap _ _ _))

end Canon.StringNet
