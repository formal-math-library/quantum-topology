import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.BundleAdjoint
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.SidePairs

/-!
# A coupon hops across a pair of sides

Words that contract still contract after a bundle of edges is contracted. A block of a morphism
between bundles beside one side of a pair may be absorbed by this side as the transpose, pass to
the other side as the morphism, and come out there as a block.

## Main results

* `Canon.StringNet.Contracts.join_bundle`: contracting a bundle;
* `Canon.StringNet.pairsTerm_hop`: the hop.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.StringNet

universe w v u t

open TuraevViro (reverseEnds)
open TuraevViro.SphereFlattening (reverseEnds_append)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] [Preadditive C] {κ : Type t} {F : κ → C}

/-- Blocks with given words and zero vectors. -/
def zeroBlocks (F : κ → C) (W : List (List (TangleEnd κ))) : List (Block F) :=
  W.map fun w => ⟨w, 0⟩

omit [PivotalCategory C] in
/-- These blocks have the given words. -/
theorem map_word_zeroBlocks (W : List (List (TangleEnd κ))) :
    (zeroBlocks F W).map Block.word = W := by
  simp [zeroBlocks, Function.comp_def]

namespace Contracts

omit [Preadditive C] in
/-- The order of the words does not matter. -/
theorem perm {W W' : List (List (TangleEnd κ))} (h : Contracts F W) (hW : W.Perm W') :
    Contracts F W' :=
  ⟨hW.flatten.nodup_iff.1 h.1, h.2.imp fun _ => Exists.imp fun _ hS => ⟨hS.1.trans hW, hS.2⟩⟩

variable [MonoidalPreadditive C] (k : Type w) [Field k] [Linear k C] [MonoidalLinear k C]

include k in
/-- A collection that fills one block may replace it. -/
theorem of_fills {X : List (List (TangleEnd κ))} {T : List (Block F)} {B : Block F}
    (h : Contracts F (X ++ [B.word])) (hf : Block.Fills T B)
    (hn : (X ++ T.map Block.word).flatten.Nodup) : Contracts F (X ++ T.map Block.word) := by
  obtain ⟨z, hz⟩ := h.exists_evaluates k (S := zeroBlocks F X ++ [B])
    (by simp [map_word_zeroBlocks])
  exact ⟨hn, _, z, by simp [map_word_zeroBlocks], hf _ z hz⟩

include k in
/-- A word may be rotated. -/
theorem rotate {l m : List (TangleEnd κ)} {W : List (List (TangleEnd κ))}
    (h : Contracts F ((l ++ m) :: W)) : Contracts F ((m ++ l) :: W) := by
  obtain ⟨z, hz⟩ := h.exists_evaluates k (S := ⟨l ++ m, 0⟩ :: zeroBlocks F W)
    (by simp [map_word_zeroBlocks])
  refine ⟨?_, _, z, ?_, .similar
    (Block.Similar.of_isRotation (Block.IsRotation.rotate l m 0).symm _) hz⟩
  · exact (List.Perm.append_right _ List.perm_append_comm).nodup_iff.1 h.1
  · simp [map_word_zeroBlocks]

variable [IsFiniteSemisimpleSpherical k C]

include k in
/-- Opposite neighbours at the end of a word may be closed. -/
theorem close {u : List (TangleEnd κ)} {a : TangleEnd κ} {W : List (List (TangleEnd κ))}
    (h : Contracts F ((u ++ [a, a.flip]) :: W)) : Contracts F (u :: W) := by
  obtain ⟨z, hz⟩ := h.exists_evaluates k
    (S := ⟨u ++ ([a, a.flip] ++ []), 0⟩ :: zeroBlocks F W) (by simp [map_word_zeroBlocks])
  have hn := h.nodup_darts (S := ⟨u ++ ([a, a.flip] ++ []), 0⟩ :: zeroBlocks F W)
    (by simp [map_word_zeroBlocks])
  have hs := Block.Step.close u a (0 : 𝟙_ C ⟶ endsObject F (u ++ ([a, a.flip] ++ [])))
    (zeroBlocks F W)
  obtain ⟨b, hm⟩ := hs.exists_move
  refine ⟨?_, _, z, ?_, hz.of_step hn hs⟩
  · refine (darts_perm_of_map_word ?_).nodup_iff.1 (hm.nodup hn)
    simp [map_word_zeroBlocks, Block.apply]
  · simp [map_word_zeroBlocks, Block.apply]

include k in
/-- Two words may be joined along an edge. -/
theorem join {u x : List (TangleEnd κ)} {a : TangleEnd κ} {W : List (List (TangleEnd κ))}
    (h : Contracts F ((u ++ [a]) :: (a.flip :: x) :: W)) : Contracts F ((u ++ x) :: W) := by
  obtain ⟨z, hz⟩ := h.exists_evaluates k
    (S := ⟨u ++ ([a] ++ []), 0⟩ :: ⟨a.flip :: x, 0⟩ :: zeroBlocks F W)
    (by simp [map_word_zeroBlocks])
  have hn := h.nodup_darts
    (S := ⟨u ++ ([a] ++ []), 0⟩ :: ⟨a.flip :: x, 0⟩ :: zeroBlocks F W)
    (by simp [map_word_zeroBlocks])
  have hs := Block.Step.join u a x (0 : 𝟙_ C ⟶ endsObject F (u ++ ([a] ++ [])))
    (0 : 𝟙_ C ⟶ endsObject F (a.flip :: x)) (zeroBlocks F W)
  obtain ⟨b, hm⟩ := hs.exists_move
  refine ⟨?_, _, z, ?_, hz.of_step hn hs⟩
  · refine (darts_perm_of_map_word ?_).nodup_iff.1 (hm.nodup hn)
    simp [map_word_zeroBlocks, Block.apply]
  · simp [map_word_zeroBlocks, Block.apply]

include k in
/-- A bundle standing beside its reverse may be closed. -/
theorem close_bundle : ∀ (s x y : List (TangleEnd κ)) {W : List (List (TangleEnd κ))},
    Contracts F ((x ++ ((s ++ reverseEnds s) ++ y)) :: W) → Contracts F ((x ++ y) :: W)
  | [], x, y, W, h => h
  | a :: s, x, y, W, h => by
    have h₁ := close_bundle s (x ++ [a]) ([a.flip] ++ y) (W := W)
      (by simpa [reverseEnds] using h)
    have h₂ : Contracts F (((x ++ [a, a.flip]) ++ y) :: W) := by simpa using h₁
    have h₃ : Contracts F (((y ++ x) ++ [a, a.flip]) :: W) := by simpa using h₂.rotate k
    exact (h₃.close k).rotate k

include k in
/-- Two words may be joined along a bundle. -/
theorem join_bundle {u s v x : List (TangleEnd κ)} (hs : s ≠ [])
    {W : List (List (TangleEnd κ))}
    (h : Contracts F ((u ++ (s ++ v)) :: (reverseEnds s ++ x) :: W)) :
    Contracts F ((u ++ (x ++ v)) :: W) := by
  obtain ⟨s, b, rfl⟩ := (List.eq_nil_or_concat' s).resolve_left hs
  have h₁ : Contracts F ((((v ++ u) ++ s) ++ [b]) :: (b.flip :: (reverseEnds s ++ x)) :: W) := by
    have : Contracts F (((u ++ (s ++ [b])) ++ v) :: (b.flip :: (reverseEnds s ++ x)) :: W) := by
      simpa [reverseEnds_append, reverseEnds] using h
    simpa using this.rotate k
  have h₂ : Contracts F (((v ++ u) ++ ((s ++ reverseEnds s) ++ x)) :: W) := by
    simpa using h₁.join k
  have h₃ : Contracts F ((v ++ (u ++ x)) :: W) := by simpa using h₂.close_bundle k
  simpa using h₃.rotate k

end Contracts

variable [MonoidalPreadditive C] (k : Type w) [Field k] [Linear k C] [MonoidalLinear k C]
  [IsFiniteSemisimpleSpherical k C]

/-- A coupon of a morphism beside one side of the first pair may hop to the other side. -/
theorem pairsTerm_hop (P P' : SidePair F) {u s x v u' s' r v' : List (TangleEnd κ)}
    (hw : P.word = u ++ (s ++ v)) (hco : P.coWord = v' ++ (s' ++ u'))
    (hw' : P'.word = u ++ (x ++ v)) (hco' : P'.coWord = v' ++ (reverseEnds r ++ u'))
    (hu : u'.map (renameEnd F) = (reverseEnds u).map (renameEnd F))
    (hv : v'.map (renameEnd F) = (reverseEnds v).map (renameEnd F))
    (hs : s'.map (renameEnd F) = (reverseEnds s).map (renameEnd F))
    (hr : (reverseEnds r).map (renameEnd F) = (reverseEnds x).map (renameEnd F))
    (hs₀ : s ≠ []) (hr₀ : r ≠ [])
    (B : endsObject F (reverseEnds x) ⟶ endsObject F (reverseEnds s))
    (B' : endsObject F (reverseEnds r) ⟶ endsObject F s') (hB : HEq B' B)
    {Q : List (SidePair F)} {R : List (Block F)}
    (hn₀ : (pairsWords (P :: Q) ++ (reverseEnds s ++ x) :: R.map Block.word).flatten.Nodup)
    (hn : (pairsWords (P' :: Q) ++ (s' ++ r) :: R.map Block.word).flatten.Nodup)
    (hc : Contracts F (pairsWords (P :: Q) ++ (reverseEnds s ++ x) :: R.map Block.word) ∨
      Contracts F (pairsWords (P' :: Q) ++ (s' ++ r) :: R.map Block.word)) :
    pairsTerm k (P :: Q) (⟨_, bundleVector F x (reverseEnds s) B⟩ :: R) =
        pairsTerm k (P' :: Q) (⟨_, bundleVector F r s' B'⟩ :: R) ∧
      Contracts F (pairsWords (P :: Q) ++ (reverseEnds s ++ x) :: R.map Block.word) ∧
      Contracts F (pairsWords (P' :: Q) ++ (s' ++ r) :: R.map Block.word) := by
  obtain ⟨pw, pc, hp⟩ := P
  obtain ⟨qw, qc, hq⟩ := P'
  dsimp only at hw hco hw' hco'
  subst hw hco hw' hco'
  classical
  let g := bendBundle F s x (bundleVector F x (reverseEnds s) B)
  let W := pairsWords Q ++ R.map Block.word
  have hM : Contracts F ((u ++ (x ++ v)) :: (v' ++ (s' ++ u')) :: W) := by
    rcases hc with hc | hc
    · refine Contracts.join_bundle k hs₀ (hc.perm (List.perm_iff_count.2 fun a => ?_))
      simp [pairsWords, SidePair.words, List.count_cons, W]
      omega
    · have h : Contracts F ((r ++ s') :: (v' ++ (reverseEnds r ++ u')) :: (u ++ (x ++ v)) :: W) :=
        (hc.perm (List.perm_iff_count.2 fun a => by
          simp [pairsWords, SidePair.words, List.count_cons, W]; omega)).rotate k
      refine (Contracts.join_bundle (u := v') (v := u') (x := s') (s := reverseEnds r) k
        (fun e => hr₀ (by
          simpa [TuraevViro.reverseEnds_reverseEnds, reverseEnds] using congrArg reverseEnds e))
        (W := (u ++ (x ++ v)) :: W) ((TuraevViro.reverseEnds_reverseEnds r).symm ▸
          h.perm (List.Perm.swap _ _ _))).perm (List.Perm.swap _ _ _)
  refine ⟨pairsTerm_transfer ⟨_, _, hp⟩ ⟨_, _, hq⟩
    (Linear.rightComp k (𝟙_ C) (padEnds F u v g))
    (Linear.rightComp k (𝟙_ C) (padEnds F v' u' B')) (fun φ ψ => ?_) (M := R) ?_
    (fun A φ ψ hA => ?_) (fun A φ ψ hA => ?_), ?_, ?_⟩
  · -- adjointness
    have h₀ := statePairing_bendBundle k u s x v B φ (ψ ≫ eqToHom (endsObject_eq_of_colours (by
      simp only [List.map_append, hv, hu, hr] :
        (v' ++ (reverseEnds r ++ u')).map (renameEnd F) =
          (reverseEnds v ++ (reverseEnds x ++ reverseEnds u)).map (renameEnd F))))
    simp only [SidePair.pairing, LinearMap.compl₂_apply, Linear.rightComp_apply]
    refine Eq.trans (congrArg _ (eq_of_heq ?_)) (h₀.trans (congrArg _ (eq_of_heq ?_)))
    · refine (comp_eqToHom_heq ..).trans (HEq.trans ?_ (comp_eqToHom_heq ..).symm)
      refine heq_comp rfl ?_ ?_ (comp_eqToHom_heq ..).symm
        (padEnds_congr_colours hv hu hr hs hB)
      · exact endsObject_eq_of_colours (by simp only [List.map_append, hv, hu, hr])
      · exact endsObject_eq_of_colours (by simp only [List.map_append, hv, hu, hs])
    · exact (comp_eqToHom_heq ..).trans ((comp_eqToHom_heq ..).trans (comp_eqToHom_heq ..).symm)
  · refine (hM.perm (List.perm_iff_count.2 fun a => ?_)).1
    simp [List.count_cons, W]
    omega
  · -- absorbed by the word
    let S := A ++ ⟨v' ++ (s' ++ u'), ψ⟩ :: R
    have hS : ((u ++ (x ++ v)) :: (v' ++ (s' ++ u')) :: W).Perm
        ((S ++ [Block.apply u v φ g]).map Block.word) := List.perm_iff_count.2 fun a => by
      have := hA.count_eq a
      simp [S, W, Block.apply, List.count_cons] at this ⊢
      omega
    have hT : ((S ++ [(⟨_, φ⟩ : Block F), ⟨_, bundleVector F x (reverseEnds s) B⟩]).map
        Block.word).Perm
        (((v' ++ (s' ++ u')) :: (u ++ (s ++ v)) :: pairsWords Q) ++
          (reverseEnds s ++ x) :: R.map Block.word) := List.perm_iff_count.2 fun a => by
      have := hA.count_eq a
      simp [S, List.count_cons] at this ⊢
      omega
    refine (scalarValue_perm k (List.perm_iff_count.2 fun a => ?_)).trans ((scalarValue_of_fills k
      (Block.Fills.apply_bendBundle hs₀ x u v (bundleVector F x (reverseEnds s) B) φ)
      (hM.perm hS) ((darts_perm_of_map_word hT).nodup_iff.2 hn₀)).trans
        (scalarValue_perm k (List.perm_iff_count.2 fun a => ?_)))
    · simp [S, SidePair.blocks, List.count_cons]
      omega
    · simp [S, g, Block.apply, List.count_cons, Linear.rightComp_apply]
  · -- absorbed by the other word
    let S := A ++ ⟨u ++ (x ++ v), φ⟩ :: R
    have hS : ((u ++ (x ++ v)) :: (v' ++ (s' ++ u')) :: W).Perm
        ((S ++ [Block.apply v' u' ψ B']).map Block.word) := List.perm_iff_count.2 fun a => by
      have := hA.count_eq a
      simp [S, W, Block.apply, List.count_cons] at this ⊢
      omega
    have hT : ((S ++ [(⟨_, bundleVector F r s' B'⟩ : Block F), ⟨_, ψ⟩]).map Block.word).Perm
        (((v' ++ (reverseEnds r ++ u')) :: (u ++ (x ++ v)) :: pairsWords Q) ++
          (s' ++ r) :: R.map Block.word) := List.perm_iff_count.2 fun a => by
      have := hA.count_eq a
      simp [S, List.count_cons] at this ⊢
      omega
    refine (scalarValue_perm k (List.perm_iff_count.2 fun a => ?_)).trans ((scalarValue_of_fills k
      (Block.Fills.apply_bundleVector hr₀ s' v' u' B' ψ)
      (hM.perm hS) ((darts_perm_of_map_word hT).nodup_iff.2 hn)).trans
        (scalarValue_perm k (List.perm_iff_count.2 fun a => ?_)))
    · simp [S, SidePair.blocks, List.count_cons]
      omega
    · simp [S, Block.apply, List.count_cons, Linear.rightComp_apply]
      omega
  · -- the old words contract
    let S := (v' ++ (s' ++ u')) :: W
    let φ : 𝟙_ C ⟶ endsObject F (u ++ (s ++ v)) := 0
    have h := Contracts.of_fills k (X := S) (B := Block.apply u v φ g)
      (hM.perm (List.perm_iff_count.2 fun a => by
        simp [S, Block.apply, List.count_cons]; omega))
      (Block.Fills.apply_bendBundle hs₀ x u v (bundleVector F x (reverseEnds s) B) φ)
      ((List.Perm.flatten (List.perm_iff_count.2 fun a => ?_)).nodup_iff.1 hn₀)
    · refine h.perm (List.perm_iff_count.2 fun a => ?_)
      simp [S, W, pairsWords, SidePair.words, List.count_cons]
      omega
    · simp [S, W, pairsWords, SidePair.words, List.count_cons]
      omega
  · -- the new words contract
    let S := (u ++ (x ++ v)) :: W
    let ψ : 𝟙_ C ⟶ endsObject F (v' ++ (reverseEnds r ++ u')) := 0
    have h := Contracts.of_fills k (X := S) (B := Block.apply v' u' ψ B')
      (hM.perm (List.perm_iff_count.2 fun a => by simp [S, Block.apply, List.count_cons]))
      (Block.Fills.apply_bundleVector hr₀ s' v' u' B' ψ)
      ((List.Perm.flatten (List.perm_iff_count.2 fun a => ?_)).nodup_iff.1 hn)
    · refine h.perm (List.perm_iff_count.2 fun a => ?_)
      simp [S, W, pairsWords, SidePair.words, List.count_cons]
      omega
    · simp [S, W, pairsWords, SidePair.words, List.count_cons]
      omega

end Canon.StringNet
