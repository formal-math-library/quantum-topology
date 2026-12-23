import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Value.Apply
import Canon.Other.Proofs.Category.Spherical
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The blocks of a tetrahedron

A state `b ⟶ a ⊗ c` of a triangle and a dual state `a ⊗ c ⟶ b` are vectors on the cyclic words
`b⁻ a⁺ c⁺` and `c⁻ a⁻ b⁺`. The four blocks of the faces of an oriented tetrahedron contract to the
functional of the tetrahedron.

## Main definitions

* `Canon.FusionCode.stateBlock`, `Canon.FusionCode.dualBlock`: the blocks of a state and of a
  dual state.

## Main results

* `Canon.FusionCode.evaluates_tetrahedron_pos`, `Canon.FusionCode.evaluates_tetrahedron_neg`: the
  blocks of a tetrahedron evaluate to its functional.
-/

open CategoryTheory MonoidalCategory ExactPairing

noncomputable section

namespace Canon.FusionCode

open StringNet StringNet.Block

universe v u w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {κ : Type w} (F : κ → C) (p q r : κ)

/-- A state of a triangle as a morphism between lines of ends. -/
def stateHom (x : F r ⟶ F p ⊗ F q) :
    endsObject F [(r, true)] ⟶ endsObject F [(p, true), (q, true)] :=
  (ρ_ (F r)).hom ≫ x ≫ F p ◁ (ρ_ (F q)).inv

/-- A dual state of a triangle as a morphism between lines of ends. -/
def dualHom (y : F p ⊗ F q ⟶ F r) :
    endsObject F [(p, true), (q, true)] ⟶ endsObject F [(r, true)] :=
  F p ◁ (ρ_ (F q)).hom ≫ y ≫ (ρ_ (F r)).inv

variable [PivotalCategory C]

/-- A dual state with its first strand bent back. -/
def dualBend (y : F p ⊗ F q ⟶ F r) :
    endsObject F [(q, true)] ⟶ endsObject F [(p, false), (r, true)] :=
  padEnds F [] [(q, true)] (s := []) (t := [(p, false), (p, true)]) (flipCup F (p, true)) ≫
    padLeft F [(p, false)] (dualHom F p q r y)

/-- The block of a state of a triangle. -/
def stateBlock (x : F r ⟶ F p ⊗ F q) : Block F :=
  ⟨[(r, false), (p, true), (q, true)],
    flipCup F (r, true) ≫ padLeft F [(r, false)] (stateHom F p q r x)⟩

/-- The block of a dual state of a triangle. -/
def dualBlock (y : F p ⊗ F q ⟶ F r) : Block F :=
  ⟨[(q, false), (p, false), (r, true)],
    flipCup F (q, true) ≫ padLeft F [(q, false)] (dualBend F p q r y)⟩

variable {F p q r}

/-- The turn with the end pointing down on the left. -/
theorem flipCup_true : flipCup F (p, true) =
    (pivotalCoevaluation (F p) ≫ ((F p)ᘁ : C) ◁ (ρ_ (F p)).inv :
      𝟙_ C ⟶ endsObject F [(p, false), (p, true)]) :=
  Category.comp_id _

/-- The turn that closes an end pointing up with the one to its right. -/
theorem capEnd_true : capEnd F (p, true) =
    (F p ◁ (ρ_ ((F p)ᘁ : C)).hom ≫ pivotalEvaluation (F p) :
      endsObject F [(p, true), (p, false)] ⟶ 𝟙_ C) :=
  rfl

/-- The turn that closes an end pointing down with the one to its right. -/
theorem capEnd_false : capEnd F (p, false) =
    (((F p)ᘁ : C) ◁ (ρ_ (F p)).hom ≫ ε_ (F p) (F p)ᘁ :
      endsObject F [(p, false), (p, true)] ⟶ 𝟙_ C) :=
  rfl

/-- An edge bent through a turn with a morphism on its far end is the morphism. -/
theorem bend_flipCup_comp (a : TangleEnd κ) {t : List (TangleEnd κ)}
    (f : endsObject F [a] ⟶ endsObject F t) :
    bend a t (flipCup F a ≫ padLeft F [a.flip] f) = f := by
  rw [bend_comp]
  refine Eq.trans (congrArg (· ≫ f) ?_) (Category.id_comp f)
  refine Eq.trans ?_ (cupEnd_capEnd_right (F := F) a)
  exact congrArg (padEnds F [a] [] (s := []) (t := [a.flip, a]) (flipCup F a) ≫ ·)
    (Category.id_comp _)

/-- A dual state bent back and straightened is the dual state. -/
theorem padLeft_dualBend_comp_capEnd (y : F p ⊗ F q ⟶ F r) :
    padLeft F [(p, true)] (dualBend F p q r y) ≫
      padEnds F [] [(r, true)] (s := [(p, true), (p, false)]) (t := []) (capEnd F (p, true)) =
        dualHom F p q r y := by
  simp only [dualBend, dualHom, flipCup_true, capEnd_true, padEnds, padLeft, List.nil_append,
    List.cons_append, tensorList_cons, tensorList_nil, tensorListAppendIso_cons,
    tensorListAppendIso_nil, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv]
  dsimp [endObject, signedObject]
  calc
    _ = 𝟙 _ ⊗≫ F p ◁ pivotalCoevaluation (F p) ▷ F q ⊗≫
          ((F p ⊗ ((F p)ᘁ : C)) ◁ y ≫ pivotalEvaluation (F p) ▷ F r) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((ρ_ (F p)).inv ≫ F p ◁ pivotalCoevaluation (F p) ≫
          (α_ (F p) (F p)ᘁ (F p)).inv ≫ pivotalEvaluation (F p) ▷ F p ≫ (λ_ (F p)).hom) ▷ F q ⊗≫
          y ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [StringNet.pivotalCoevaluation_pivotalEvaluation]; monoidal

/-- Cutting a word elsewhere gives a rotated block. -/
theorem exists_rotation_reassoc (l m : List (TangleEnd κ)) {w : List (TangleEnd κ)}
    (φ : 𝟙_ C ⟶ endsObject F (l ++ m)) (h : m ++ l = w) :
    ∃ φ' : 𝟙_ C ⟶ endsObject F w, IsRotation (⟨l ++ m, φ⟩ : Block F) ⟨w, φ'⟩ := by
  subst h
  exact ⟨_, .rotate l m φ⟩

omit [PivotalCategory C] in
/-- Words with equal entries give equal blocks. -/
theorem exists_eq_of_word_eq {l w : List (TangleEnd κ)} (φ : 𝟙_ C ⟶ endsObject F l) (h : l = w) :
    ∃ φ' : 𝟙_ C ⟶ endsObject F w, (⟨l, φ⟩ : Block F) = ⟨w, φ'⟩ := by
  subst h; exact ⟨φ, rfl⟩

/-- A segment may be brought to the end of a word by a rotation. -/
theorem exists_rotation_last (l s rr : List (TangleEnd κ))
    (φ : 𝟙_ C ⟶ endsObject F (l ++ (s ++ rr))) :
    ∃ φ' : 𝟙_ C ⟶ endsObject F ((rr ++ l) ++ (s ++ [])),
      IsRotation (⟨_, φ⟩ : Block F) ⟨_, φ'⟩ := by
  obtain ⟨φ₁, h₁⟩ := exists_eq_of_word_eq φ (List.append_assoc l s rr).symm
  rw [h₁]
  exact exists_rotation_reassoc _ _ φ₁ (by simp)

/-- A block of a state joins along its middle side by applying the state. -/
theorem evaluates_stateBlock {l rr : List (TangleEnd κ)}
    (φ : 𝟙_ C ⟶ endsObject F (l ++ ([(r, true)] ++ rr))) (x : F r ⟶ F p ⊗ F q)
    {S : List (Block F)} {z : End (𝟙_ C)} (hn : (l ++ ([(r, true)] ++ rr)).Nodup)
    (h : Evaluates (Block.apply l rr φ (stateHom F p q r x) :: S) z) :
    Evaluates (⟨_, φ⟩ :: stateBlock F p q r x :: S) z := by
  obtain ⟨φ', hφ⟩ := exists_rotation_last l [(r, true)] rr φ
  refine .similar (Similar.of_isRotation hφ _) (.step (Step.join _ (r, true) _ φ' _ S) ?_)
  show Evaluates (Block.apply _ [] φ' (bend (r, true) [(p, true), (q, true)]
    (flipCup F (r, true) ≫ padLeft F [(r, false)] (stateHom F p q r x))) :: S) z
  erw [bend_flipCup_comp (r, true) (stateHom F p q r x)]
  exact .similar (Similar.of_isRotation (hφ.apply hn (by simp) _).symm S) h

/-- A block of a dual state joins along one outer side and is closed along the other by applying
the dual state. -/
theorem evaluates_dualBlock {l rr : List (TangleEnd κ)}
    (φ : 𝟙_ C ⟶ endsObject F (l ++ ([(p, true), (q, true)] ++ rr))) (y : F p ⊗ F q ⟶ F r)
    {S : List (Block F)} {z : End (𝟙_ C)} (hn : (l ++ ([(p, true), (q, true)] ++ rr)).Nodup)
    (hn' : (l ++ ([(p, true), (p, false), (r, true)] ++ rr)).Nodup)
    (h : Evaluates (Block.apply l rr φ (dualHom F p q r y) :: S) z) :
    Evaluates (⟨_, φ⟩ :: dualBlock F p q r y :: S) z := by
  obtain ⟨φ₁, h₁⟩ := exists_rotation_last l [(p, true), (q, true)] rr φ
  obtain ⟨φ', h₂⟩ : ∃ φ', φ' = φ₁ ≫ eqToHom (congrArg (endsObject F)
      (by simp : (rr ++ l) ++ ([(p, true), (q, true)] ++ []) =
        ((rr ++ l) ++ [(p, true)]) ++ ([(q, true)] ++ []))) := ⟨_, rfl⟩
  have hφ : IsRotation (⟨_, φ⟩ : Block F) ⟨_, φ'⟩ := by
    refine h₁.trans ?_
    convert IsRotation.refl (F := F) _ using 1
    exact ext' (by simp) (h₂ ▸ comp_eqToHom_heq ..)
  refine .similar (Similar.of_isRotation hφ _) (.step (Step.join _ (q, true) _ φ' _ S) ?_)
  show Evaluates (Block.apply _ [] φ' (bend (q, true) [(p, false), (r, true)]
    (flipCup F (q, true) ≫ padLeft F [(q, false)] (dualBend F p q r y))) :: S) z
  erw [bend_flipCup_comp (q, true) (dualBend F p q r y)]
  -- read the joined block with the opposite ends of `p` next to one another
  let B := Block.apply ((rr ++ l) ++ [(p, true)]) [] φ' (dualBend F p q r y)
  obtain ⟨ψ, hψ⟩ := exists_eq_of_word_eq (F := F) B.vector
    (show B.word = (rr ++ l) ++ ([(p, true), (p, false)] ++ [(r, true)]) by simp [B, Block.apply])
  have hn₂ : ((rr ++ l) ++ ([(p, true), (p, false)] ++ [(r, true)])).Nodup := by
    refine (List.Perm.nodup_iff ?_).1 hn'
    simpa using (List.perm_append_comm
      (l₁ := l ++ [(p, true), (p, false), (r, true)]) (l₂ := rr))
  obtain ⟨ψ', hψ'⟩ := exists_rotation_last (rr ++ l) [(p, true), (p, false)] [(r, true)] ψ
  refine .similar (Similar.of_isRotation ((show IsRotation B ⟨_, ψ⟩ by
    convert IsRotation.refl (F := F) B using 1; exact hψ.symm).trans hψ') S)
    (.step (Step.close _ (p, true) ψ' S) ?_)
  refine .similar (Similar.of_isRotation
    (IsRotation.apply (s := [(p, true), (p, false)]) (t := []) hψ' hn₂ (by simp)
      (capEnd F (p, true))).symm S) ?_
  refine .similar (Similar.of_isRotation ?_ S) h
  refine (IsRotation.symm ((h₁.apply hn (by simp) (dualHom F p q r y)).trans ?_))
  convert IsRotation.refl (F := F) _ using 1
  refine ext' (by simp [Block.apply]) ?_
  simp only [Block.apply]
  have hB : HEq ψ (φ' ≫ padEnds F ((rr ++ l) ++ [(p, true)]) [] (dualBend F p q r y)) := by
    have := hψ
    injection this with _ hv
    exact hv.symm
  rw [← padLeft_dualBend_comp_capEnd y, padEnds_comp]
  erw [← Category.assoc φ₁]
  refine endsComp_heq F (s := []) (s' := []) rfl (by simp) (by simp) ?_
    ((padEnds_padEnds F [] [(r, true)] (rr ++ l) [] _).trans
      (SlicedNet.padEnds_congr (by simp) (by simp) rfl rfl HEq.rfl)).symm
  refine hB.trans ?_
  refine endsComp_heq F (s := []) (s' := []) rfl (by simp) (by simp)
    (h₂ ▸ comp_eqToHom_heq ..) ?_
  refine HEq.symm ?_
  exact (SlicedNet.padEnds_congr rfl rfl rfl rfl (padEnds_nil_right F [(p, true)] _).symm).trans
    ((padEnds_padEnds F (s := [(q, true)]) (t := [(p, false), (r, true)]) [(p, true)] []
      (rr ++ l) [] (dualBend F p q r y)).trans
      (SlicedNet.padEnds_congr rfl rfl rfl rfl HEq.rfl))

variable [IsSpherical C]

/-- A turn with an endomorphism on it closes to the trace of the endomorphism. -/
theorem evaluates_closed (f : κ) (T : F f ⟶ F f) :
    Evaluates [(⟨[(f, false), (f, true)], flipCup F (f, true) ≫
        padLeft F [(f, false)] (t := [(f, true)]) (s := [(f, true)])
          ((ρ_ (F f)).hom ≫ T ≫ (ρ_ (F f)).inv)⟩ : Block F)] (catTrace T) := by
  let φ : 𝟙_ C ⟶ endsObject F ([] ++ ([(f, false), TangleEnd.flip (f, false)] ++ [])) :=
    flipCup F (f, true) ≫ padLeft F [(f, false)] (s := [(f, true)]) (t := [(f, true)])
      ((ρ_ (F f)).hom ≫ T ≫ (ρ_ (F f)).inv)
  refine .step (Step.close [] (f, false) φ []) ?_
  have hz : (Block.apply [] [] (t := []) φ (capEnd F (f, false))).vector = catTrace T := by
    rw [IsSpherical.trace_eq]
    simp only [φ, Block.apply, rightCatTrace, rightQuantumTrace, pivotalCoevaluation, flipCup_true,
      capEnd_false, padEnds, padLeft, List.nil_append, List.cons_append, tensorList_cons,
      tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom,
      Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
      MonoidalCategory.whiskerLeft_comp]
    dsimp [endObject, signedObject]
    monoidal
  have e : Block.apply [] [] (t := []) φ (capEnd F (f, false)) = ⟨[], catTrace T⟩ :=
    ext' rfl (heq_of_eq hz)
  rw [e]
  have := Evaluates.scalar (F := F) [catTrace T]
  rwa [List.prod_singleton] at this

variable {a b c d e f : κ}

/-- The blocks of the faces `023`, `012`, `123`, `013` of a positive tetrahedron evaluate to its
functional. -/
theorem evaluates_tetrahedron_pos (hn : [a, b, c, d, e, f].Nodup) (β : F f ⟶ F d ⊗ F b)
    (δ : F b ⟶ F c ⊗ F a) (α : F d ⊗ F c ⟶ F e) (γ : F e ⊗ F a ⟶ F f) :
    Evaluates [stateBlock F d b f β, stateBlock F c a b δ, dualBlock F d c e α, dualBlock F e a f γ]
      (catTrace (β ≫ F d ◁ δ ≫ (α_ (F d) (F c) (F a)).inv ≫ α ▷ F a ≫ γ)) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false] at hn
  obtain ⟨⟨hab, hac, had, hae, haf⟩, ⟨hbc, hbd, hbe, hbf⟩, ⟨hcd, hce, hcf⟩,
      ⟨hde, hdf⟩, hef, -⟩ := hn
  refine evaluates_stateBlock (l := [(f, false), (d, true)]) (rr := []) _ δ
      (by simp [*, eq_comm]) ?_
  refine evaluates_dualBlock (l := [(f, false)]) (rr := [(a, true)]) _ α (by simp [*, eq_comm])
      (by simp [*, eq_comm]) ?_
  refine evaluates_dualBlock (l := [(f, false)]) (rr := []) _ γ (by simp [*, eq_comm])
      (by simp [*, eq_comm]) ?_
  convert evaluates_closed (F := F) f (β ≫ F d ◁ δ ≫ (α_ _ _ _).inv ≫ α ▷ F a ≫ γ) using 2
  refine ext' rfl (heq_of_eq ?_)
  simp only [Block.apply, stateHom, dualHom, padEnds, padLeft, List.nil_append,
    List.cons_append, tensorList_cons, tensorList_nil, tensorListAppendIso_cons,
    tensorListAppendIso_nil, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv]
  dsimp [endObject, signedObject]
  monoidal

/-- The blocks of the faces `013`, `123`, `012`, `023` of a negative tetrahedron evaluate to its
functional. -/
theorem evaluates_tetrahedron_neg (hn : [a, b, c, d, e, f].Nodup) (α : F e ⟶ F d ⊗ F c)
    (γ : F f ⟶ F e ⊗ F a) (β : F d ⊗ F b ⟶ F f) (δ : F c ⊗ F a ⟶ F b) :
    Evaluates [stateBlock F e a f γ, stateBlock F d c e α, dualBlock F c a b δ, dualBlock F d b f β]
      (catTrace (γ ≫ α ▷ F a ≫ (α_ (F d) (F c) (F a)).hom ≫ F d ◁ δ ≫ β)) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false] at hn
  obtain ⟨⟨hab, hac, had, hae, haf⟩, ⟨hbc, hbd, hbe, hbf⟩, ⟨hcd, hce, hcf⟩,
      ⟨hde, hdf⟩, hef, -⟩ := hn
  refine evaluates_stateBlock (l := [(f, false)]) (rr := [(a, true)]) _ α (by simp [*, eq_comm]) ?_
  refine evaluates_dualBlock (l := [(f, false), (d, true)]) (rr := []) _ δ (by simp [*, eq_comm])
      (by simp [*, eq_comm]) ?_
  refine evaluates_dualBlock (l := [(f, false)]) (rr := []) _ β (by simp [*, eq_comm])
      (by simp [*, eq_comm]) ?_
  convert evaluates_closed (F := F) f (γ ≫ α ▷ F a ≫ (α_ _ _ _).hom ≫ F d ◁ δ ≫ β) using 2
  refine ext' rfl (heq_of_eq ?_)
  simp only [Block.apply, stateHom, dualHom, padEnds, padLeft, List.nil_append,
    List.cons_append, tensorList_cons, tensorList_nil, tensorListAppendIso_cons,
    tensorListAppendIso_nil, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv]
  dsimp [endObject, signedObject]
  monoidal

end Canon.FusionCode

end
