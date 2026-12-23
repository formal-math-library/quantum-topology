import Canon.Other.Proofs.Lemmas.Category.Center.Induction.Fusion
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.CouponColours
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.StateLines
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.SurgeryColours
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.SurgeryPicture
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.TurnInsertion

/-!
# The value of the code of surgery on a closed braid

Over dual bases the steps drawn at a letter add up to its morphism of the induced half-braiding,
weighted by the inverse dimension of the state below the tunnel. So the value of the code of surgery
on a closed braid is the sum of the traces of the closed braid on induced objects over states, which
is the colouring sum of the centre.

## Main results

* `Canon.BraidSurgery.colouredTerm_eq_stateComposite`: the term of a colouring;
* `Canon.BraidSurgery.colouringSum_closeUp_eq_categoryValue`: the colouring sum of the centre.
-/

open CategoryTheory MonoidalCategory Module

noncomputable section

namespace Canon.BraidSurgery

open InducedLine (stateObj stateMove)
open StateSum (traceScalar)
open FusionCode
open DrinfeldCenter (inductionBlock inductionBlockInv)

universe w u' v' i

section

variable {n m : ℕ} {v : BraidWord (n + 1)} {c : Fin (n + 1) → Fin m} {ι : Type i}
  (hv : 0 < v.length) (hT : EveryStrandOver v) (hc : BraidWord.topColours c v = c)
  (hcyc : ∀ x y : Place v, colourAt v c x = colourAt v c y → (flow v).SameCycle x y)
  (hU : ∀ l, ∃ t, colourAt v c (t, underPos v t) = l)
  {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [RightRigidCategory C]
  {s : ι → C} {X : Fin m → C} {j : Fin v.length → ι} {F : Fin (v.length * 5) → C}
  (hup : ∀ x, F (segmentAt v c .up x) = s (j (pieceAt v x)))
  (hdown : ∀ x, F (segmentAt v c .down x) = s (j (pieceAt v x)))
  (hcentre : ∀ x, F (segmentAt v c .centre x) = X (colourAt v c x))

/-- Three objects that are those of a marked summand make it. -/
theorem stateObj_eq {a y b : C} {l : Fin m} {i : ι} (ha : a = s i) (hy : y = X l) (hb : b = s i) :
    (a ⊗ y) ⊗ (bᘁ : C) = stateObj s X (l, i) := by
  subst ha hy hb
  rfl

include hT hcyc hU hup hdown hcentre in
omit [Category.{v'} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The objects of the names below a letter. -/
theorem colour_namesAt (t : Fin v.length) (q : Fin (n + 1)) :
    F (segmentOf hv c (namesAt v t q).1) = s (j (pieceAt v (t, q))) ∧
      F (segmentOf hv c (namesAt v t q).2.1) = X (colourAt v c (t, q)) ∧
      F (segmentOf hv c (namesAt v t q).2.2) = s (j (pieceAt v (t, q))) := by
  simp only [namesAt, segmentOf_nameAt hv hT hcyc hU _ _ t.isLt.le, placeAbove_of_lt hv t.isLt]
  exact ⟨hup _, hcentre _, hdown _⟩

include hT hup hdown in
omit [Category.{v'} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The objects of the names born at the tunnel of a letter. -/
theorem colour_born_over (t : Fin v.length) :
    F (segmentOf hv c (.inl (t, overPos v t), .up)) = s (j t) ∧
      F (segmentOf hv c (.inl (t, overPos v t), .down)) = s (j t) := by
  have h := (pieceAt_flow hT (t, overPos v t)).trans (if_pos (isTunnel_iff.2 rfl))
  exact ⟨(hup _).trans (congrArg (fun z => s (j z)) h),
    (hdown _).trans (congrArg (fun z => s (j z)) h)⟩

include hT hc hup hdown hcentre in
omit [Category.{v'} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The objects of the names born on the handle of a letter. -/
theorem colour_born_under (t : Fin v.length) :
    F (segmentOf hv c (.inl (t, underPos v t), .up)) = s (j (pieceAt v (t, underPos v t))) ∧
      F (segmentOf hv c (.inl (t, underPos v t), .centre)) = X (colourAt v c (t, underPos v t)) ∧
      F (segmentOf hv c (.inl (t, underPos v t), .down)) =
        s (j (pieceAt v (t, underPos v t))) := by
  have h := (pieceAt_flow hT (t, underPos v t)).trans (if_neg (not_isTunnel_underPos t))
  exact ⟨(hup _).trans (congrArg (fun z => s (j z)) h),
    (hcentre _).trans (congrArg X (colourAt_flow hc _)),
    (hdown _).trans (congrArg (fun z => s (j z)) h)⟩

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [PivotalCategory C] [IsFiniteSemisimpleSpherical k C] [Fintype ι]
  (hs : IsSplittingFamily k s) (hδ0 : ∀ i, qdim k (s i) ≠ 0)

include hT hc in
/-- A morphism that is the block of the move of a letter is, in any multiple, the morphism of the
letter. -/
theorem heq_smul_stateLetter (t : Fin v.length) (a : k) {Y Z : C} (f : Y ⟶ Z)
    (hf : HEq ((stateMove hs (fun i => PivotalCategory.pivotalIso (s i)) (fun i => qdim k (s i)) X
        (((v.get t).1 : ℕ), (v.get t).2) (j t)).hom
        (stateLine hv c j t.castSucc (v.get t).1.castSucc)
        (stateLine hv c j t.castSucc (v.get t).1.succ)) f)
    (eY : Y = stateObj s X (stateLine hv c j t.castSucc (v.get t).1.castSucc) ⊗
      stateObj s X (stateLine hv c j t.castSucc (v.get t).1.succ))
    (eZ : Z = stateObj s X (stateLine hv c j t.succ (v.get t).1.castSucc) ⊗
      stateObj s X (stateLine hv c j t.succ (v.get t).1.succ)) :
    HEq (a • f) (a • stateLetter hT hc hv hs (fun i => PivotalCategory.pivotalIso (s i))
      (fun i => qdim k (s i)) X j t) := by
  subst eY eZ
  rw [eq_of_heq ((stateLetter_heq hT hc hv hs _ _ X j t).symm.trans hf)]

include hT hc in
/-- The morphism of a letter whose strand over comes from the lower left is the block of the
induced half-braiding, on the states and colours of its places. -/
theorem stateLetter_heq_over (t : Fin v.length) (hb : (v.get t).2 = true) (a : k) :
    HEq (a • DrinfeldCenter.inductionBlock hs (X (colourAt v c (t, overPos v t)))
        ((s (j (pieceAt v (t, underPos v t))) ⊗ X (colourAt v c (t, underPos v t))) ⊗
          ((s (j (pieceAt v (t, underPos v t))))ᘁ : C))
        (j (pieceAt v (t, overPos v t))) (j t))
      (a • stateLetter hT hc hv hs (fun i => PivotalCategory.pivotalIso (s i))
        (fun i => qdim k (s i)) X j t) := by
  have ho : overPos v t = (v.get t).1.castSucc := by rw [overPos, hb]; rfl
  have hu : underPos v t = (v.get t).1.succ := by rw [underPos, hb]; rfl
  obtain ⟨-, h₁, h₂⟩ := stateLine_move hT hs (fun i => PivotalCategory.pivotalIso (s i))
    (fun i => qdim k (s i)) X hc hv j t
  refine heq_smul_stateLetter hv hT hc hs t a _ ?_ ?_ ?_
  · rw [hb, stateLine_castSucc, stateLine_castSucc, ← ho, ← hu]
    exact HEq.rfl
  · rw [stateLine_castSucc, stateLine_castSucc, ← ho, ← hu]
    rfl
  · rw [h₁, h₂, hb, stateLine_castSucc, stateLine_castSucc, ← ho, ← hu]
    rfl

include hT hc in
/-- The morphism of a letter whose strand over comes from the lower right is the block of the
inverse of the induced half-braiding, on the states and colours of its places. -/
theorem stateLetter_heq_under (t : Fin v.length) (hb : (v.get t).2 = false) (a : k) :
    HEq (a • DrinfeldCenter.inductionBlockInv hs (fun i => PivotalCategory.pivotalIso (s i))
        (fun i => qdim k (s i)) (X (colourAt v c (t, overPos v t)))
        ((s (j (pieceAt v (t, underPos v t))) ⊗ X (colourAt v c (t, underPos v t))) ⊗
          ((s (j (pieceAt v (t, underPos v t))))ᘁ : C))
        (j (pieceAt v (t, overPos v t))) (j t))
      (a • stateLetter hT hc hv hs (fun i => PivotalCategory.pivotalIso (s i))
        (fun i => qdim k (s i)) X j t) := by
  have ho : overPos v t = (v.get t).1.succ := by rw [overPos, hb]; rfl
  have hu : underPos v t = (v.get t).1.castSucc := by rw [underPos, hb]; rfl
  obtain ⟨-, h₁, h₂⟩ := stateLine_move hT hs (fun i => PivotalCategory.pivotalIso (s i))
    (fun i => qdim k (s i)) X hc hv j t
  refine heq_smul_stateLetter hv hT hc hs t a _ ?_ ?_ ?_
  · rw [hb, stateLine_castSucc, stateLine_castSucc, ← ho, ← hu]
    exact HEq.rfl
  · rw [stateLine_castSucc, stateLine_castSucc, ← ho, ← hu]
    rfl
  · rw [h₁, h₂, hb, stateLine_castSucc, stateLine_castSucc, ← ho, ← hu]
    rfl

variable {hs}

variable (hF : ∀ p, F ((code v c).nextUpper p) = F p)

include hT hc hcyc hU hup hdown hcentre hδ0

/-- **A letter whose strand over comes from the lower left, summed**: the steps drawn by the
vectors of its two sides add over dual bases up to its morphism, weighted by the inverse dimension
of the state below. -/
theorem exists_letter_over (t : Fin v.length) (hb : (v.get t).2 = true) {τ : Type*} [Fintype τ]
    [DecidableEq τ] (b₀ : Basis τ k (𝟙_ C ⟶ endsObject F ((code v c).sideWord t false))) :
    ∃ M : (𝟙_ C ⟶ endsObject F ((code v c).sideWord t false)) →
        (𝟙_ C ⟶ endsObject F ((code v c).sideWord t true)) →
        (stateObj s X (stateLine hv c j t.castSucc (v.get t).1.castSucc) ⊗
            stateObj s X (stateLine hv c j t.castSucc (v.get t).1.succ) ⟶
          stateObj s X (stateLine hv c j t.succ (v.get t).1.castSucc) ⊗
            stateObj s X (stateLine hv c j t.succ (v.get t).1.succ)),
      (∀ φ ψ, ∃ S : List (StringNet.Block (F ∘ segmentOf hv c)),
        IsDrawnOn (List.ofFn (namesAt v t)) (List.ofFn (namesAt v ((t : ℕ) + 1)))
            (LineMove.stepAt (stateLine_move hT hs (fun i => PivotalCategory.pivotalIso (s i))
              (fun i => qdim k (s i)) X hc hv j t).1 (M φ ψ)) S ∧
          S.map (StringNet.Block.rename F (segmentOf hv c)) =
            [⟨(code v c).sideWord t false, φ⟩, ⟨(code v c).sideWord t true, ψ⟩]) ∧
      ∑ i, M (b₀ i) (pairingDualBasis ((code v c).sidePairing k hF t)
          ((code v c).sidePairing_flip_bijective hF t) b₀ i) =
        (qdim k (s (j (pieceAt v (t, overPos v t)))))⁻¹ •
          stateLetter hT hc hv hs (fun i => PivotalCategory.pivotalIso (s i))
            (fun i => qdim k (s i)) X j t := by
  have ho : overPos v t = (v.get t).1.castSucc := by rw [overPos, hb]; rfl
  have hu : underPos v t = (v.get t).1.succ := by rw [underPos, hb]; rfl
  set G := F ∘ segmentOf hv c
  set a : EndName v × EndName v × EndName v := namesAt v t (overPos v t) with ha
  set b : EndName v × EndName v × EndName v := namesAt v t (underPos v t) with hb₀
  set a' : EndName v × EndName v × EndName v := ((.inl (t, underPos v t), .up),
    (.inl (t, underPos v t), .centre), (.inl (t, underPos v t), .down)) with ha'
  set b' : EndName v × EndName v × EndName v :=
    ((.inl (t, overPos v t), .up), a.2.1, (.inl (t, overPos v t), .down)) with hb'
  set i₀ := j (pieceAt v (t, overPos v t))
  set B₀ := j (pieceAt v (t, underPos v t))
  set Y₀ := colourAt v c (t, underPos v t)
  set X₀ := colourAt v c (t, overPos v t)
  -- the objects of the names
  obtain ⟨hO, hX₀, hO'⟩ := colour_namesAt hv hT hcyc hU hup hdown hcentre t (overPos v t)
  obtain ⟨hP, hQ, hR⟩ := colour_namesAt hv hT hcyc hU hup hdown hcentre t (underPos v t)
  obtain ⟨hN, hN'⟩ := colour_born_over hv hT hup hdown t
  obtain ⟨hP₂, hQ₂, hR₂⟩ := colour_born_under hv hT hc hup hdown hcentre t
  obtain ⟨hwR, hwL⟩ := renameEnds_over hv hT hc hcyc hU t hb (a := a) (b := b) (a' := a')
    (b' := b') rfl rfl rfl rfl
  have hobjR : endsObject F ((code v c).sideWord t false) =
      endsObject G
        [(a.2.2, true), (b'.2.2, false), (b.2.2, true), (b.2.1, false), (b.1, false)] := by
    rw [← hwR]; exact StringNet.endsObject_renameEnds F _ _
  have hobjL : endsObject F ((code v c).sideWord t true) =
      endsObject G [(a'.1, true), (a'.2.1, true), (a'.2.2, false), (b'.1, true), (a.1, false)] := by
    rw [← hwL]; exact StringNet.endsObject_renameEnds F _ _
  let eR := Linear.homCongr k (Iso.refl (𝟙_ C)) (eqToIso hobjR)
  let eL := Linear.homCongr k (Iso.refl (𝟙_ C)) (eqToIso hobjL)
  have heR : ∀ φ, HEq (eR φ) φ := fun φ => by
    show HEq ((𝟙 _ ≫ φ) ≫ eqToHom hobjR) φ
    exact (comp_eqToHom_heq ..).trans (heq_of_eq (Category.id_comp φ))
  have heL : ∀ ψ, HEq (eL ψ) ψ := fun ψ => by
    show HEq ((𝟙 _ ≫ ψ) ≫ eqToHom hobjL) ψ
    exact (comp_eqToHom_heq ..).trans (heq_of_eq (Category.id_comp ψ))
  have e₀ : stateObj s X (stateLine hv c j t.castSucc (v.get t).1.castSucc) ⊗
      stateObj s X (stateLine hv c j t.castSucc (v.get t).1.succ) =
        tripleObj G a ⊗ tripleObj G b := by
    rw [stateLine_castSucc, stateLine_castSucc, ← ho, ← hu]
    exact congrArg₂ (· ⊗ ·) (stateObj_eq hO hX₀ hO').symm (stateObj_eq hP hQ hR).symm
  have e₁ : tripleObj G a' ⊗ tripleObj G b' =
      stateObj s X (stateLine hv c j t.succ (v.get t).1.castSucc) ⊗
        stateObj s X (stateLine hv c j t.succ (v.get t).1.succ) := by
    have h₀ := stateLine_succ_exchange hT hc hv j t (underPos v t)
    have h₁ := stateLine_succ_exchange hT hc hv j t (overPos v t)
    rw [stateLine_castSucc, if_neg (underPos_ne_overPos t)] at h₀
    rw [stateLine_castSucc, if_pos rfl] at h₁
    have hxo : exchange v t (overPos v t) = underPos v t := by
      rw [ho, hu]; exact Equiv.swap_apply_left _ _
    have hxu : exchange v t (underPos v t) = overPos v t := by
      rw [ho, hu]; exact Equiv.swap_apply_right _ _
    rw [hxu, ho] at h₀
    rw [hxo, hu] at h₁
    rw [h₀, h₁]
    exact congrArg₂ (· ⊗ ·) (stateObj_eq hP₂ hQ₂ hR₂) (stateObj_eq hN hX₀ hN')
  refine ⟨fun φ ψ => eqToHom e₀ ≫
    DrinfeldCenter.strand (G a.2.1) (overLeft (eL ψ)) (overRight (eR φ)) ≫ eqToHom e₁,
    fun φ ψ => exists_drawn_step_over hv hT hc hcyc hU hup hdown hcentre t hb _ φ ψ rfl rfl rfl
      rfl (eL ψ) (eR φ) (heL ψ) (heR φ)
      ((eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)), ?_⟩
  -- the sum over dual bases
  have e := endsObject_overWords (hO.trans hO'.symm) (hN.trans hN'.symm) (hP₂.trans hP.symm)
    (hQ₂.trans hQ.symm) (hR₂.trans hR.symm)
  have hpair : ∀ x y, castPairing k _ e (eR x) (eL y) = (code v c).sidePairing k hF t x y :=
    fun x y => StringNet.statePairing_colour k
      (show StringNet.renameEnds F ((code v c).sideWord t false) = _ by rw [← hwR])
      (heR x) (((comp_eqToHom_heq ..).trans (heL y)).trans (comp_eqToHom_heq ..).symm)
  simp only [← Preadditive.comp_sum, ← Preadditive.sum_comp]
  refine eq_of_heq ((eqToHom_comp_heq ..).trans ((comp_eqToHom_heq ..).trans ?_))
  refine HEq.trans (heq_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    ((heq_sum_strand
      hs hδ0 hO hO' hN hN' hP hR hP₂ hR₂ hQ hQ₂ hX₀ e (b₀.map eR)).trans
        (stateLetter_heq_over hv hT hc hs t hb _))
  exact congrArg₂ (fun x y => DrinfeldCenter.strand (G a.2.1) (overLeft x) (overRight y))
    (pairingDualBasis_map _ _ (castPairing k _ e) (castPairing_flip_bijective _ e) eR eL hpair
      b₀ i).symm (Basis.map_apply b₀ eR i).symm

/-- **A letter whose strand over comes from the lower right, summed**: the steps drawn by the
vectors of its two sides add over dual bases up to its morphism, weighted by the inverse dimension
of the state below. -/
theorem exists_letter_under (hδ : ∀ i, rightQuantumTrace (PivotalCategory.pivotalIso (s i)).inv =
      qdim k (s i) • 𝟙 (𝟙_ C)) (t : Fin v.length) (hb : (v.get t).2 = false) {τ : Type*} [Fintype τ]
    [DecidableEq τ] (b₀ : Basis τ k (𝟙_ C ⟶ endsObject F ((code v c).sideWord t false))) :
    ∃ M : (𝟙_ C ⟶ endsObject F ((code v c).sideWord t false)) →
        (𝟙_ C ⟶ endsObject F ((code v c).sideWord t true)) →
        (stateObj s X (stateLine hv c j t.castSucc (v.get t).1.castSucc) ⊗
            stateObj s X (stateLine hv c j t.castSucc (v.get t).1.succ) ⟶
          stateObj s X (stateLine hv c j t.succ (v.get t).1.castSucc) ⊗
            stateObj s X (stateLine hv c j t.succ (v.get t).1.succ)),
      (∀ φ ψ, ∃ S : List (StringNet.Block (F ∘ segmentOf hv c)),
        IsDrawnOn (List.ofFn (namesAt v t)) (List.ofFn (namesAt v ((t : ℕ) + 1)))
            (LineMove.stepAt (stateLine_move hT hs (fun i => PivotalCategory.pivotalIso (s i))
              (fun i => qdim k (s i)) X hc hv j t).1 (M φ ψ)) S ∧
          S.map (StringNet.Block.rename F (segmentOf hv c)) =
            [⟨(code v c).sideWord t false, φ⟩, ⟨(code v c).sideWord t true, ψ⟩]) ∧
      ∑ i, M (b₀ i) (pairingDualBasis ((code v c).sidePairing k hF t)
          ((code v c).sidePairing_flip_bijective hF t) b₀ i) =
        (qdim k (s (j (pieceAt v (t, overPos v t)))))⁻¹ •
          stateLetter hT hc hv hs (fun i => PivotalCategory.pivotalIso (s i))
            (fun i => qdim k (s i)) X j t := by
  have ho : overPos v t = (v.get t).1.succ := by rw [overPos, hb]; rfl
  have hu : underPos v t = (v.get t).1.castSucc := by rw [underPos, hb]; rfl
  set G := F ∘ segmentOf hv c
  set a : EndName v × EndName v × EndName v := namesAt v t (overPos v t) with ha
  set b : EndName v × EndName v × EndName v := namesAt v t (underPos v t) with hb₀
  set a' : EndName v × EndName v × EndName v := ((.inl (t, underPos v t), .up),
    (.inl (t, underPos v t), .centre), (.inl (t, underPos v t), .down)) with ha'
  set b' : EndName v × EndName v × EndName v :=
    ((.inl (t, overPos v t), .up), a.2.1, (.inl (t, overPos v t), .down)) with hb'
  set i₀ := j (pieceAt v (t, overPos v t))
  set B₀ := j (pieceAt v (t, underPos v t))
  set Y₀ := colourAt v c (t, underPos v t)
  set X₀ := colourAt v c (t, overPos v t)
  -- the objects of the names
  obtain ⟨hO, hX₀, hO'⟩ := colour_namesAt hv hT hcyc hU hup hdown hcentre t (overPos v t)
  obtain ⟨hP, hQ, hR⟩ := colour_namesAt hv hT hcyc hU hup hdown hcentre t (underPos v t)
  obtain ⟨hN, hN'⟩ := colour_born_over hv hT hup hdown t
  obtain ⟨hP₂, hQ₂, hR₂⟩ := colour_born_under hv hT hc hup hdown hcentre t
  obtain ⟨hwR, hwL⟩ := renameEnds_under hv hT hc hcyc hU t hb (a := a) (b := b) (a' := a')
    (b' := b') rfl rfl rfl rfl
  have hobjR : endsObject F ((code v c).sideWord t false) =
      endsObject G
        [(a.2.2, true), (b'.2.2, false), (a'.1, true), (a'.2.1, true), (a'.2.2, false)] := by
    rw [← hwR]; exact StringNet.endsObject_renameEnds F _ _
  have hobjL : endsObject F ((code v c).sideWord t true) =
      endsObject G [(b.2.2, true), (b.2.1, false), (b.1, false), (b'.1, true), (a.1, false)] := by
    rw [← hwL]; exact StringNet.endsObject_renameEnds F _ _
  let eR := Linear.homCongr k (Iso.refl (𝟙_ C)) (eqToIso hobjR)
  let eL := Linear.homCongr k (Iso.refl (𝟙_ C)) (eqToIso hobjL)
  have heR : ∀ φ, HEq (eR φ) φ := fun φ => by
    show HEq ((𝟙 _ ≫ φ) ≫ eqToHom hobjR) φ
    exact (comp_eqToHom_heq ..).trans (heq_of_eq (Category.id_comp φ))
  have heL : ∀ ψ, HEq (eL ψ) ψ := fun ψ => by
    show HEq ((𝟙 _ ≫ ψ) ≫ eqToHom hobjL) ψ
    exact (comp_eqToHom_heq ..).trans (heq_of_eq (Category.id_comp ψ))
  have e₀ : stateObj s X (stateLine hv c j t.castSucc (v.get t).1.castSucc) ⊗
      stateObj s X (stateLine hv c j t.castSucc (v.get t).1.succ) =
        tripleObj G b ⊗ tripleObj G a := by
    rw [stateLine_castSucc, stateLine_castSucc, ← ho, ← hu]
    exact congrArg₂ (· ⊗ ·) (stateObj_eq hP hQ hR).symm (stateObj_eq hO hX₀ hO').symm
  have e₁ : tripleObj G b' ⊗ tripleObj G a' =
      stateObj s X (stateLine hv c j t.succ (v.get t).1.castSucc) ⊗
        stateObj s X (stateLine hv c j t.succ (v.get t).1.succ) := by
    have h₀ := stateLine_succ_exchange hT hc hv j t (underPos v t)
    have h₁ := stateLine_succ_exchange hT hc hv j t (overPos v t)
    rw [stateLine_castSucc, if_neg (underPos_ne_overPos t)] at h₀
    rw [stateLine_castSucc, if_pos rfl] at h₁
    have hxo : exchange v t (overPos v t) = underPos v t := by
      rw [ho, hu]; exact Equiv.swap_apply_right _ _
    have hxu : exchange v t (underPos v t) = overPos v t := by
      rw [ho, hu]; exact Equiv.swap_apply_left _ _
    rw [hxu, ho] at h₀
    rw [hxo, hu] at h₁
    rw [h₀, h₁]
    exact congrArg₂ (· ⊗ ·) (stateObj_eq hN hX₀ hN') (stateObj_eq hP₂ hQ₂ hR₂)
  refine ⟨fun φ ψ => eqToHom e₀ ≫
    DrinfeldCenter.coStrand (G a.2.1) (underLeft (eL ψ)) (underRight (eR φ)) ≫ eqToHom e₁,
    fun φ ψ => exists_drawn_step_under hv hT hc hcyc hU hup hdown hcentre t hb _ φ ψ rfl rfl rfl
      rfl (eL ψ) (eR φ) (heL ψ) (heR φ)
      ((eqToHom_comp_heq ..).trans (comp_eqToHom_heq ..)), ?_⟩
  -- the sum over dual bases
  have e := endsObject_underWords (hO.trans hO'.symm) (hN.trans hN'.symm) (hP.trans hP₂.symm)
    (hQ.trans hQ₂.symm) (hR.trans hR₂.symm)
  have hpair : ∀ x y, castPairing k _ e (eR x) (eL y) = (code v c).sidePairing k hF t x y :=
    fun x y => StringNet.statePairing_colour k
      (show StringNet.renameEnds F ((code v c).sideWord t false) = _ by rw [← hwR])
      (heR x) (((comp_eqToHom_heq ..).trans (heL y)).trans (comp_eqToHom_heq ..).symm)
  simp only [← Preadditive.comp_sum, ← Preadditive.sum_comp]
  refine eq_of_heq ((eqToHom_comp_heq ..).trans ((comp_eqToHom_heq ..).trans ?_))
  refine HEq.trans (heq_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    ((heq_sum_coStrand
      hs hδ0 hO hO' hN hN' hP hR hP₂ hR₂ hQ hQ₂ hX₀ hδ e (b₀.map eR)).trans
        (stateLetter_heq_under hv hT hc hs t hb _))
  exact congrArg₂ (fun x y => DrinfeldCenter.coStrand (G a.2.1) (underLeft x) (underRight y))
    (pairingDualBasis_map _ _ (castPairing k _ e) (castPairing_flip_bijective _ e) eR eL hpair
      b₀ i).symm (Basis.map_apply b₀ eR i).symm

/-- **The term of a colouring**: the trace of the composite of the letters, weighted by the
inverse dimensions of the states below the tunnels. -/
theorem colouredTerm_eq_stateComposite (hδ : ∀ i,
      rightQuantumTrace (PivotalCategory.pivotalIso (s i)).inv = qdim k (s i) • 𝟙 (𝟙_ C))
    (hunder : ∀ x : Place v, (x.1 : ℕ) = 0 →
      ∃ t : Fin v.length, (flow v)^[(t : ℕ)] x = (t, underPos v t)) :
    (code v c).colouredTerm k hF =
      (∏ t, (qdim k (s (j (pieceAt v (t, overPos v t)))))⁻¹) *
        traceScalar k _ (stateComposite hT hc hv hs (fun i => PivotalCategory.pivotalIso (s i))
          (fun i => qdim k (s i)) X j) := by
  classical
  let b : ∀ t, Basis (Fin (finrank k (𝟙_ C ⟶ endsObject F ((code v c).sideWord t false)))) k
      (𝟙_ C ⟶ endsObject F ((code v c).sideWord t false)) := fun t => finBasis k _
  have hM := fun t => (Bool.dichotomy (v.get t).2).elim
    (fun hb => exists_letter_under (hs := hs) hv hT hc hcyc hU hup hdown hcentre hδ0 hF hδ t hb
      (b t))
    fun hb => exists_letter_over (hs := hs) hv hT hc hcyc hU hup hdown hcentre hδ0 hF t hb (b t)
  choose M hM hsum using hM
  rw [CrossingCode.colouredTerm_eq_sum_of_evaluates k (isSimple_code hT hc hcyc) hF
    (fun φ ψ => evaluates_sideBlocks hv hT hc hcyc hU hup hdown hcentre k hunder
      fun t => hM t (φ t) (ψ t)) b, ← map_sum]
  refine (congrArg (traceScalar k _) ?_).trans ((map_smul _ _ _).trans (smul_eq_mul _ _))
  rw [stateComposite, ← Preadditive.sum_comp, ← Linear.smul_comp]
  refine congrArg (· ≫ eqToHom _) ?_
  have h := LineMove.composite_smul_sum
    (fun τ : Fin (v.length + 1) => tensorList (stateObj s X) (List.ofFn (stateLine hv c j τ)))
    (fun _ => (1 : k)) fun t i => LineMove.stepAt (stateLine_move hT hs
      (fun i => PivotalCategory.pivotalIso (s i)) (fun i => qdim k (s i)) X hc hv j t).1
        (M t (b t i) (pairingDualBasis ((code v c).sidePairing k hF t)
          ((code v c).sidePairing_flip_bijective hF t) (b t) i))
  simp only [Finset.prod_const_one, one_smul] at h
  rw [← h]
  have e : ∀ t : Fin v.length, (∑ i, LineMove.stepAt (stateLine_move hT hs
      (fun i => PivotalCategory.pivotalIso (s i)) (fun i => qdim k (s i)) X hc hv j t).1
        (M t (b t i) (pairingDualBasis ((code v c).sidePairing k hF t)
          ((code v c).sidePairing_flip_bijective hF t) (b t) i))) =
      (qdim k (s (j (pieceAt v (t, overPos v t)))))⁻¹ • LineMove.stepAt (stateLine_move hT hs
        (fun i => PivotalCategory.pivotalIso (s i)) (fun i => qdim k (s i)) X hc hv j t).1
          (stateLetter hT hc hv hs (fun i => PivotalCategory.pivotalIso (s i))
            (fun i => qdim k (s i)) X j t) := fun t => by
    have h₁ := LineMove.stepAt_smul_sum (stateLine_move hT hs
      (fun i => PivotalCategory.pivotalIso (s i)) (fun i => qdim k (s i)) X hc hv j t).1 (1 : k)
        fun i => M t (b t i) (pairingDualBasis ((code v c).sidePairing k hF t)
          ((code v c).sidePairing_flip_bijective hF t) (b t) i)
    have h₂ := LineMove.stepAt_smul_sum (stateLine_move hT hs
      (fun i => PivotalCategory.pivotalIso (s i)) (fun i => qdim k (s i)) X hc hv j t).1
        (qdim k (s (j (pieceAt v (t, overPos v t)))))⁻¹ fun _ : Unit =>
          stateLetter hT hc hv hs (fun i => PivotalCategory.pivotalIso (s i))
            (fun i => qdim k (s i)) X j t
    simp only [one_smul] at h₁
    simp only [Fintype.sum_unique] at h₂
    rw [← h₁, hsum t, h₂]
  simp only [e]
  have h₃ := LineMove.composite_smul_sum
    (fun τ : Fin (v.length + 1) => tensorList (stateObj s X) (List.ofFn (stateLine hv c j τ)))
    (fun t => (qdim k (s (j (pieceAt v (t, overPos v t)))))⁻¹) fun t (_ : Unit) =>
      LineMove.stepAt (stateLine_move hT hs (fun i => PivotalCategory.pivotalIso (s i))
        (fun i => qdim k (s i)) X hc hv j t).1
          (stateLetter hT hc hv hs (fun i => PivotalCategory.pivotalIso (s i))
            (fun i => qdim k (s i)) X j t)
  simpa only [Fintype.sum_unique] using h₃

end

/-- Every piece stops at exactly one tunnel, so a product over the states below the tunnels is one
over all pieces. -/
theorem prod_pieceAt_overPos {n : ℕ} {v : BraidWord (n + 1)} (hT : EveryStrandOver v) {M : Type*}
    [CommMonoid M] (g : Fin v.length → M) :
    ∏ t, g (pieceAt v (t, overPos v t)) = ∏ t, g t :=
  have h : Function.LeftInverse (stop v) fun t => pieceAt v (t, overPos v t) :=
    fun _ => (stop_eq_iff hT).2 rfl
  (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 h.injective)).prod_comp g

section Centre

attribute [local instance 10000] RibbonCategory.pivotalCategory

variable {k : Type w} [Field k] [IsAlgClosed k] {A : Type u'} [Category.{v'} A] [Abelian A]
  [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] [RigidCategory A]
  [PivotalCategory A] [IsFusionCategory k A] [Limits.HasFiniteBiproducts A]
  [IsFiniteSemisimpleSpherical k A]
  [IsFusionCategory k (DrinfeldCenter A)] [RibbonCategory (DrinfeldCenter A)]
  [Finite (SimpleClass (DrinfeldCenter A))]
  [∀ W : SimpleClass (DrinfeldCenter A), HasScalarEnd_o k W.rep]
  [IsFiniteSemisimpleSpherical k (DrinfeldCenter A)]

/-- **The colouring sum of the centre on a closed braid is the value of the code of surgery** on
it, exactly, when every component is over at some letter and every strand is under at some letter
on its way up. -/
theorem colouringSum_closeUp_eq_categoryValue
    (hpiv : ∀ X : DrinfeldCenter A,
      (RibbonCategory.pivotalIso X).hom.f = (PivotalCategory.pivotalIso X.1).hom)
    {ι : Type i} [Fintype ι] {s : ι → A} (hs : IsSplittingFamily k s) {u₀ : ι} (e : s u₀ ≅ 𝟙_ A)
    (hu : qdim k (s u₀) = 1) (h1 : 𝟙 (𝟙_ A) ≠ 0) (hδ0 : ∀ i, qdim k (s i) ≠ 0)
    {n m : ℕ} {v : BraidWord (n + 1)} (hv : 0 < v.length) (f : Fin (n + 1) → Fin m)
    (hf : Function.Surjective f) (w : BraidWord (n + 1))
    (hw : v = w.map (Prod.map Fin.rev _root_.id))
    (h : BraidWord.topColours (f ∘ Fin.rev) v = f ∘ Fin.rev)
    (hcyc : ∀ p q, f p = f q → (BraidGroup.toPerm (BraidGroup.ofWord w)).SameCycle p q)
    (hover : ∀ l, ∃ x : Place v, colourAt v (f ∘ Fin.rev) x = l ∧ x.2 = overPos v x.1)
    (hunder : ∀ x : Place v, (x.1 : ℕ) = 0 →
      ∃ t : Fin v.length, (flow v)^[(t : ℕ)] x = (t, underPos v t))
    (hd : (SlicedTangle.closeUp (BraidWord.cutClosure (Coupon := SlicedTangle.NoCoupon (Fin m))
      (f ∘ Fin.rev) v h)).IsComponentLabelled) :
    colouringSum k (DrinfeldCenter A) _ hd = (code v (f ∘ Fin.rev)).categoryValue k s := by
  classical
  have hcyc' := sameCycle_of_colourAt_eq hw h hcyc
  have hT : EveryStrandOver v := everyStrandOver hcyc' hover
  have hU : ∀ l, ∃ t, colourAt v (f ∘ Fin.rev) (t, underPos v t) = l := fun l => by
    obtain ⟨x, rfl, -⟩ := hover l
    exact exists_colourAt_underPos h hunder x
  rw [colouringSum_closeUp_eq_sum_stateComposite (h0 := hv) hpiv hs e hu h1 hδ0 f hf w hw h hcyc
    hover hd, categoryValue_code_eq_sum hT h hcyc' k s hU]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc (∏ l, qdim k (s (a l))), colouredTerm_eq_stateComposite (hs := hs)
    (X := fun l => s (a l)) (j := j) hv hT h hcyc' hU ?_ ?_ ?_ hδ0
    ((isSimple_code hT h hcyc').segmentColour_nextUpper s (Fin.append a j))
    (fun i => rightQuantumTrace_pivotalIso_inv (s i)) hunder,
    prod_pieceAt_overPos hT (fun t => (qdim k (s (j t)))⁻¹), ← mul_assoc (∏ t, qdim k (s (j t))),
    ← Finset.prod_mul_distrib, Finset.prod_congr rfl (fun t _ => mul_inv_cancel₀ (hδ0 (j t))),
    Finset.prod_const_one, one_mul]
  all_goals intro x; rw [segmentColour_segmentAt hT h hcyc' _ hU]; simp [slotCircle]

end Centre

end Canon.BraidSurgery
