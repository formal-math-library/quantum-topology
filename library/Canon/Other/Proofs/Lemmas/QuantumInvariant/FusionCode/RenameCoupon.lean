import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.Hop

/-!
# A bundle renamed by an identity coupon

A bundle of edges in one word of a pair of sides may be renamed by a coupon of an identity beside
this word, and the sum over dual bases on the pairs stays the same.

## Main results

* `Canon.StringNet.pairsTerm_rename`: the renaming.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.StringNet

universe w v u t

open TuraevViro (reverseEnds)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] [Preadditive C] [MonoidalPreadditive C] {κ : Type t} {F : κ → C}
  (k : Type w) [Field k] [Linear k C] [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]

/-- A bundle in the word of the first pair may be renamed by a coupon of an identity. -/
theorem pairsTerm_rename (P P' : SidePair F) {u r s v : List (TangleEnd κ)}
    (hw : P.word = u ++ (reverseEnds r ++ v)) (hw' : P'.word = u ++ (s ++ v))
    (hco : P'.coWord = P.coWord) (hr : r ≠ [])
    (ho : endsObject F (reverseEnds r) = endsObject F s)
    {Q : List (SidePair F)} {R : List (Block F)}
    (hn : (pairsWords (P :: Q) ++ (s ++ r) :: R.map Block.word).flatten.Nodup)
    (hc : Contracts F (pairsWords (P' :: Q) ++ R.map Block.word) ∨
      Contracts F (pairsWords (P :: Q) ++ (s ++ r) :: R.map Block.word)) :
    pairsTerm k (P' :: Q) R =
        pairsTerm k (P :: Q) (⟨_, bundleVector F r s (eqToHom ho)⟩ :: R) ∧
      Contracts F (pairsWords (P' :: Q) ++ R.map Block.word) ∧
      Contracts F (pairsWords (P :: Q) ++ (s ++ r) :: R.map Block.word) := by
  classical
  obtain ⟨pw, co, hp⟩ := P
  obtain ⟨qw, qc, hq⟩ := P'
  dsimp only at hw hw' hco
  subst hw hw' hco
  let Wd := pairsWords Q ++ R.map Block.word
  have hM : Contracts F ((u ++ (s ++ v)) :: qc :: Wd) := by
    rcases hc with hc | hc
    · exact hc.perm (List.perm_iff_count.2 fun a => by
        simp [pairsWords, SidePair.words, List.count_cons, Wd]; omega)
    · have h : Contracts F ((r ++ s) :: (u ++ (reverseEnds r ++ v)) :: qc :: Wd) :=
        (hc.perm (List.perm_iff_count.2 fun a => by
          simp [pairsWords, SidePair.words, List.count_cons, Wd]; omega)).rotate k
      exact Contracts.join_bundle (u := u) (v := v) (x := s) (s := reverseEnds r) k
        (fun e => hr (by
          simpa [TuraevViro.reverseEnds_reverseEnds, reverseEnds] using congrArg reverseEnds e))
        ((TuraevViro.reverseEnds_reverseEnds r).symm ▸ h.perm (List.Perm.swap _ _ _))
  -- renaming does not change the colours
  have hcol : (u ++ (reverseEnds r ++ v)).map (renameEnd F) =
      (u ++ (s ++ v)).map (renameEnd F) := by
    have e := congrArg reverseEnds ((TuraevViro.reverseEnds_map_mapEnd F _).trans
      (hp.symm.trans (hq.trans (TuraevViro.reverseEnds_map_mapEnd F _).symm)))
    rwa [TuraevViro.reverseEnds_reverseEnds, TuraevViro.reverseEnds_reverseEnds] at e
  have ho' : endsObject F (u ++ (reverseEnds r ++ v)) = endsObject F (u ++ (s ++ v)) :=
    endsObject_eq_of_colours hcol
  have happ : ∀ φ : 𝟙_ C ⟶ endsObject F (u ++ (reverseEnds r ++ v)),
      φ ≫ padEnds F u v (eqToHom ho) = φ ≫ eqToHom ho' := fun φ => by
    refine eq_of_heq (heq_comp rfl rfl rfl HEq.rfl ?_)
    have h₀ : (reverseEnds r).map (renameEnd F) = s.map (renameEnd F) := by
      simp only [List.map_append, List.append_cancel_left_eq, List.append_cancel_right_eq] at hcol
      exact hcol
    refine (padEnds_congr_colours (f' := 𝟙 (endsObject F s)) rfl rfl h₀ rfl
      (eqToHom_heq_id_cod _ _ _)).trans ?_
    rw [show padEnds F u v (𝟙 (endsObject F s)) = 𝟙 _ from padEnds_eqToHom F u v rfl]
    exact (eqToHom_heq_id_cod _ _ _).symm
  refine ⟨(pairsTerm_transfer ⟨_, qc, hp⟩ ⟨_, qc, hq⟩
    (Linear.rightComp k (𝟙_ C) (eqToHom ho')) LinearMap.id (fun φ ψ => ?_) (M := R) ?_
    (fun A φ ψ hA => ?_) (fun A φ ψ hA => ?_)).symm, ?_, ?_⟩
  · let L := (u ++ (reverseEnds r ++ v)).map (renameEnd F)
    let φ' : 𝟙_ C ⟶ endsObject id L :=
      φ ≫ eqToHom (endsObject_renameEnds id F _).symm
    let ψ' : 𝟙_ C ⟶ endsObject id (reverseEnds L) := ψ ≫ eqToHom
      ((endsObject_renameEnds id F qc).symm.trans (congrArg (endsObject id)
        (hp.trans (TuraevViro.reverseEnds_map_mapEnd F _).symm)))
    rw [LinearMap.id_apply, Linear.rightComp_apply,
      SidePair.pairing_eq_of_map_word k _ (L := L) rfl (φ' := φ') (comp_eqToHom_heq ..)
        (ψ' := ψ') (comp_eqToHom_heq ..),
      SidePair.pairing_eq_of_map_word k ⟨_, _, hq⟩ (L := L) hcol.symm (φ' := φ')
        ((comp_eqToHom_heq ..).trans (comp_eqToHom_heq ..).symm)
        (ψ' := ψ') (comp_eqToHom_heq ..)]
  · refine ((hM.perm (List.perm_iff_count.2 fun a => ?_))).1
    simp [List.count_cons, Wd]
    omega
  · let S := A ++ ⟨qc, ψ⟩ :: R
    have hS : ((u ++ (s ++ v)) :: qc :: Wd).Perm
        ((S ++ [Block.apply u v φ (eqToHom ho)]).map Block.word) :=
      List.perm_iff_count.2 fun a => by
        have := hA.count_eq a
        simp [S, Wd, Block.apply, List.count_cons] at this ⊢
        omega
    have hT : ((S ++ [(⟨_, bundleVector F r s (eqToHom ho)⟩ : Block F), ⟨_, φ⟩]).map
        Block.word).Perm ((qc :: (u ++ (reverseEnds r ++ v)) :: pairsWords Q) ++
          (s ++ r) :: R.map Block.word) := List.perm_iff_count.2 fun a => by
      have := hA.count_eq a
      simp [S, List.count_cons] at this ⊢
      omega
    refine (scalarValue_perm k (List.perm_iff_count.2 fun a => ?_)).trans
      ((scalarValue_of_fills k
        (Block.Fills.apply_bundleVector hr s u v (eqToHom ho) φ)
        (hM.perm hS) ((darts_perm_of_map_word hT).nodup_iff.2 hn)).trans
        (scalarValue_perm k (List.perm_iff_count.2 fun a => ?_)))
    · simp [S, SidePair.blocks, List.count_cons]
      omega
    · simp [S, Block.apply, List.count_cons, happ]
  · rfl
  · exact hM.perm (List.perm_iff_count.2 fun a => by
      simp [pairsWords, SidePair.words, List.count_cons, Wd]; omega)
  · let φ : 𝟙_ C ⟶ endsObject F (u ++ (reverseEnds r ++ v)) := 0
    have h := Contracts.of_fills k (X := qc :: Wd) (B := Block.apply u v φ (eqToHom ho))
      (hM.perm (List.perm_iff_count.2 fun a => by simp [Block.apply, List.count_cons]; omega))
      (Block.Fills.apply_bundleVector hr s u v (eqToHom ho) φ)
      ((List.Perm.flatten (List.perm_iff_count.2 fun a => ?_)).nodup_iff.1 hn)
    · refine h.perm (List.perm_iff_count.2 fun a => ?_)
      simp [Wd, pairsWords, SidePair.words, List.count_cons]
      omega
    · simp [Wd, pairsWords, SidePair.words, List.count_cons]
      omega

end Canon.StringNet
