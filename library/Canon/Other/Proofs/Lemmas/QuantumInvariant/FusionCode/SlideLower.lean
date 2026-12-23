import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.SlideWords
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.Congr
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.TailContraction
import Canon.Other.Proofs.Lemmas.QuantumInvariant.TuraevViro.PairingSymm
import Canon.Other.Proofs.Lemmas.StateSum.ContractionExcept
import Canon.Other.Proofs.Lemmas.StateSum.PairingTransfer

/-!
# Sliding a lower circle keeps the term of a colouring

Joining the short segments between the circle slid over and the new circle closes the right of the
new circle along its tail. Closing the tail is adjoint to putting the vector of the circle slid
over beside one on the left of the slid circle, and vectors side by side may stand apart. So the
sums over dual bases at the slid circle agree.

## Main results

* `Canon.CrossingCode.SlideData.colouredTerm_eq`: the term of a colouring is unchanged.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon

universe w v u t t'

namespace StringNet.PlanarWords

variable {κ : Type t}

open TuraevViro (reverseEnds)

/-- Closing opposite neighbours one after another keeps planarity. -/
theorem IsPlanar.close_nested : ∀ (m u : List (TangleEnd κ)) {R : List (List (TangleEnd κ))},
    IsPlanar ((u ++ (m ++ reverseEnds m)) :: R) → IsPlanar (u :: R)
  | [], u, R, h => by simpa [reverseEnds] using h
  | a :: m, u, R, h => by
    have h₁ : IsPlanar (([a.flip] ++ (u ++ [a]) ++ (m ++ reverseEnds m)) :: R) := by
      refine h.of_isRotated ?_
      simpa [reverseEnds] using List.isRotated_append
        (l := u ++ [a] ++ (m ++ reverseEnds m)) (l' := [a.flip])
    have h₂ := IsPlanar.close_nested m _ h₁
    refine IsPlanar.close (a := a) (h₂.of_isRotated ?_)
    simpa using List.isRotated_append (l := [a.flip]) (l' := u ++ [a])

/-- A vertex joined to one on the reverse of its tail leaves a planar collection. -/
theorem IsPlanar.contract {l m : List (TangleEnd κ)} {R : List (List (TangleEnd κ))}
    (h : IsPlanar (reverseEnds m :: (l ++ m) :: R)) :
    IsPlanar (l :: R) := by
  rcases List.eq_nil_or_concat' m with rfl | ⟨m, a, rfl⟩
  · refine ⟨by simpa [reverseEnds] using h.nodup, fun b hb => ?_, fun E hE => ?_⟩
    · simpa [reverseEnds] using h.flip_mem b (by simpa [reverseEnds] using hb)
    · obtain ⟨col, h1, h2⟩ := h.exists_colour E fun w hw => by
        rcases List.mem_cons.1 hw with rfl | hw
        · rfl
        · exact hE w (by simpa using hw)
      exact ⟨col, fun b hb => h1 b (by simpa [reverseEnds] using hb),
        fun w hw => h2 w (by simp at hw ⊢; tauto)⟩
  · have hr : reverseEnds (m ++ [a]) = a.flip :: reverseEnds m :=
      StringNet.reverseEnds_concat m a
    rw [hr, ← List.append_assoc] at h
    have h₁ := (h.perm (List.Perm.swap ..)).join
    rw [List.append_assoc] at h₁
    exact IsPlanar.close_nested m l h₁

end StringNet.PlanarWords

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

section Words

variable {κ : Type t} {κ' : Type t'} {F : κ → C} {F' : κ' → C}

/-- Rebracketing depends only on the objects of the ends. -/
theorem tensorListAppendIso_congr {l m : List (TangleEnd κ)} {l' m' : List (TangleEnd κ')}
    (hl : l'.map (endObject F') = l.map (endObject F))
    (hm : m'.map (endObject F') = m.map (endObject F)) :
    HEq (tensorListAppendIso (endObject F') l' m').inv
      (tensorListAppendIso (endObject F) l m).inv := by
  have h := tensorListAppendIso_inv_relabel (f := endObject F) (f' := (id : C → C))
    (g := endObject F) (fun _ => rfl) l m
  have h' := tensorListAppendIso_inv_relabel (f := endObject F') (f' := (id : C → C))
    (g := endObject F') (fun _ => rfl) l' m'
  rw [hl, hm] at h'
  exact h'.symm.trans h

/-- Vectors side by side as the tensor of the second with the object of the first word. -/
theorem TuraevViro.sideBySide_eq [PivotalCategory C] {l m : List (TangleEnd κ)}
    (φ : 𝟙_ C ⟶ endsObject F l) (ψ : 𝟙_ C ⟶ endsObject F m) :
    sideBySide F φ ψ = φ ≫ (ρ_ (endsObject F l)).inv ≫
      endsObject F l ◁ ψ ≫ (tensorListAppendIso (endObject F) l m).inv := by
  refine congrArg (φ ≫ ·) ?_
  have hp : HEq (padEnds F l [] (s := []) (t := m) ψ) (padLeft F l (s := []) (t := m) ψ) :=
    padEnds_nil_right F l (s := []) (t := m) ψ
  refine eq_of_heq ((eqToHom_comp_heq ..).trans ((comp_eqToHom_heq ..).trans (hp.trans ?_)))
  simp only [padLeft]
  rw [tensorListAppendIso_nil_right]
  erw [Category.assoc]
  exact eqToHom_comp_heq ..

end Words

/-- Vectors side by side depend only on the objects of the ends. -/
theorem TuraevViro.sideBySide_congr [PivotalCategory C] {κ : Type t} {κ' : Type t'} {F : κ → C}
    {F' : κ' → C} {l m : List (TangleEnd κ)}
    {l' m' : List (TangleEnd κ')} (hl : l'.map (endObject F') = l.map (endObject F))
    (hm : m'.map (endObject F') = m.map (endObject F)) {φ : 𝟙_ C ⟶ endsObject F l}
    {φ' : 𝟙_ C ⟶ endsObject F' l'} (hφ : HEq φ' φ) {ψ : 𝟙_ C ⟶ endsObject F m}
    {ψ' : 𝟙_ C ⟶ endsObject F' m'} (hψ : HEq ψ' ψ) :
    HEq (sideBySide F' φ' ψ') (sideBySide F φ ψ) := by
  have key : ∀ {A A' B B' D D' : C} (_ : A = A') (_ : B = B') (_ : D = D') {f : 𝟙_ C ⟶ A}
      {f' : 𝟙_ C ⟶ A'} (_ : HEq f' f) {g : 𝟙_ C ⟶ B} {g' : 𝟙_ C ⟶ B'} (_ : HEq g' g)
      {i : A ⊗ B ⟶ D} {i' : A' ⊗ B' ⟶ D'} (_ : HEq i' i),
      HEq (f' ≫ (ρ_ A').inv ≫ A' ◁ g' ≫ i') (f ≫ (ρ_ A).inv ≫ A ◁ g ≫ i) := by
    rintro _ _ _ _ _ _ rfl rfl rfl f f' hf g g' hg i i' hi
    rw [eq_of_heq hf, eq_of_heq hg, eq_of_heq hi]
  rw [sideBySide_eq, sideBySide_eq]
  exact key (tensorList_congr hl).symm (tensorList_congr hm).symm
    (tensorList_congr (by rw [List.map_append, List.map_append, hl, hm])).symm
    hφ hψ (tensorListAppendIso_congr hl hm)


variable [PivotalCategory C] [Preadditive C] (k : Type w) [Field k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]

open TuraevViro (reverseEnds sideBySide contractTail)
open StringNet (renameEnd renameEnds Block)

namespace CrossingCode

variable {g g' n n₁ : ℕ} {c : CrossingCode g g' n} {c₁ : CrossingCode g g' n₁} {F₁ : Fin n₁ → C}

omit [PivotalCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- The objects of the ends on a side are those of its crossings. -/
theorem map_endObject_sideWord {F : Fin n → C} (hF : ∀ p, F (c.nextUpper p) = F p) (j : Fin g')
    (left : Bool) : (c.sideWord j left).map (endObject F) =
      (c.crossWord j left).map (endObject F) := by
  simp only [crossWord, sideWord, List.map_map]
  refine List.map_congr_left fun p _ => ?_
  obtain ⟨h₁, h₂⟩ := colour_sideEnd hF left p
  simp only [Function.comp_apply, crossEnd, endObject, h₁, h₂]

omit [PivotalCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- The reversed right of a lower circle has the objects of its left. -/
theorem map_endObject_reverseEnds_sideWord {F : Fin n → C} (hF : ∀ p, F (c.nextUpper p) = F p)
    (j : Fin g') : (reverseEnds (c.sideWord j false)).map (endObject F) =
      (c.sideWord j true).map (endObject F) := by
  rw [map_endObject_sideWord hF j true, ← reverseEnds_crossWord, TuraevViro.reverseEnds_eq,
    TuraevViro.reverseEnds_eq, List.map_reverse, List.map_reverse]
  refine congrArg List.reverse ?_
  simp only [sideWord, crossWord, List.map_map]
  refine List.map_congr_left fun p _ => ?_
  obtain ⟨h₁, h₂⟩ := colour_sideEnd hF false p
  simp only [Function.comp_apply, crossEnd, endObject, TangleEnd.flip, h₁, h₂]

omit [PivotalCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- Renamed words have the objects of the composed colours. -/
theorem map_endObject_renameEnds (π : Fin n → Fin n₁) (L : List (TangleEnd (Fin n))) :
    (renameEnds π L).map (endObject F₁) = L.map (endObject (F₁ ∘ π)) := by
  simp only [renameEnds, List.map_map]
  exact List.map_congr_left fun a _ => rfl

namespace SlideData

variable (d : SlideData c c₁) (h : c.IsSimple) (hF : ∀ p, (F₁ ∘ d.long) (c.nextUpper p) =
    (F₁ ∘ d.long) p)
  (hF₁ : ∀ p, F₁ (c₁.nextUpper p) = F₁ p)

include h hF₁ in
omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategory C]
    [Preadditive C]
  [MonoidalPreadditive C] in
/-- Both crossings at the copy have the colour of the segment. -/
theorem colour_old (p : Fin n) : F₁ (d.old p) = F₁ (d.long p) ∧
    (p ∈ c.lower d.over → F₁ (d.mate p) = F₁ (d.long p)) := by
  by_cases hp : p ∈ c.lower d.over
  · have := hF₁ (d.shortEnd p).1
    rw [d.nextUpper_shortEnd h hp] at this
    cases hs : c.isPositive p <;>
      simp [shortEnd, long, hp, hs] at this ⊢ <;> exact this.symm
  · simp [long, hp]

include h hF hF₁ in
omit [PivotalCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- The left sides off the slid circle keep their objects. -/
theorem map_endObject_left {i : Fin g'} (hi : i ≠ d.slid) :
    (c₁.sideWord i true).map (endObject F₁) = (c.sideWord i true).map
        (endObject (F₁ ∘ d.long)) := by
  rw [map_endObject_sideWord hF₁, map_endObject_sideWord hF, crossWord, crossWord,
    d.lower_of_ne i hi, cond_true, cond_true, ← List.map_reverse]
  simp only [List.map_map]
  refine List.map_congr_left fun p _ => ?_
  simp only [Function.comp_apply, crossEnd, endObject, d.isPositive_old, (d.colour_old h hF₁ p).1]

include h in
omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategory C]
    [Preadditive C]
  [MonoidalPreadditive C] in
/-- The rights off the slid circle are renamed. -/
theorem sideWord_false_of_ne {i : Fin g'} (hi : i ≠ d.slid) :
    c₁.sideWord i false = renameEnds d.long (c.sideWord i false) :=
  d.sideWord_of_ne h hi false (by simp)

/-- The circles other than the two of the slide. -/
def rest : List (Fin g') := ((List.finRange g').erase d.slid).erase d.over

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategory C]
    [Preadditive C]
  [MonoidalPreadditive C] in
/-- All circles: the two of the slide and the others. -/
theorem perm_rest : (List.finRange g').Perm (d.slid :: d.over :: d.rest) :=
  (List.perm_cons_erase (List.mem_finRange d.slid)).trans ((List.perm_cons_erase
    ((List.mem_erase_of_ne d.slid_ne_over.symm).2 (List.mem_finRange d.over))).cons _)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategory C]
    [Preadditive C]
  [MonoidalPreadditive C] in
/-- The other circles are others. -/
theorem ne_of_mem_rest {i : Fin g'} (hi : i ∈ d.rest) : i ≠ d.slid ∧ i ≠ d.over := by
  have hn := List.nodup_finRange g'
  rw [d.perm_rest.nodup_iff, List.nodup_cons, List.nodup_cons] at hn
  exact ⟨fun e => hn.1 (List.mem_cons_of_mem _ (e ▸ hi)), fun e => hn.2.1 (e ▸ hi)⟩

include h hF₁ in
omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategory C]
    [Preadditive C]
  [MonoidalPreadditive C] in
/-- The colours of the segments of the old code are constant along its upper circles. -/
theorem colour_long_nextUpper (p : Fin n) :
    (F₁ ∘ d.long) (c.nextUpper p) = (F₁ ∘ d.long) p := by
  obtain ⟨h₁, h₂⟩ := d.colour_old h hF₁ (c.nextUpper p)
  have e : F₁ (d.first (c.nextUpper p)) = F₁ (d.long (c.nextUpper p)) := by
    by_cases hq : c.nextUpper p ∈ c.lower d.over ∧ c.isPositive (c.nextUpper p) = false
    · simp [first, hq, h₂ hq.1]
    · simp [first, hq, h₁]
  rw [Function.comp_apply, Function.comp_apply, ← e, ← d.nextUpper_long h, hF₁]

variable (φ : ∀ i, 𝟙_ C ⟶ endsObject (F₁ ∘ d.long) (c.sideWord i false))
  (ψ : ∀ i, 𝟙_ C ⟶ endsObject (F₁ ∘ d.long) (c.sideWord i true))

/-- The renamed blocks of the circles other than the two of the slide. -/
def restBlocks : List (Block F₁) :=
  d.rest.flatMap fun i => [(⟨_, ψ i⟩ : Block (F₁ ∘ d.long)).rename F₁ d.long,
    (⟨_, φ i⟩ : Block (F₁ ∘ d.long)).rename F₁ d.long]

/-- The renamed blocks that the slide does not touch. -/
def keptBlocks : List (Block F₁) :=
  (⟨_, φ d.over⟩ : Block (F₁ ∘ d.long)).rename F₁ d.long :: d.restBlocks φ ψ

/-- What is left of the new blocks when the short segments are closed. -/
def midBlocks (b : 𝟙_ C ⟶ endsObject F₁ (renameEnds d.long (c.sideWord d.slid false)))
    (y : 𝟙_ C ⟶ endsObject F₁ (c₁.sideWord d.slid true)) : List (Block F₁) :=
  d.keptBlocks φ ψ ++ [⟨_, y⟩, ⟨_, b⟩]

include h in
omit [PivotalCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- The blocks left when the short segments are closed are planar. -/
theorem isPlanar_midBlocks (h₁ : c₁.IsPlanar)
    (b : 𝟙_ C ⟶ endsObject F₁ (renameEnds d.long (c.sideWord d.slid false)))
    (y : 𝟙_ C ⟶ endsObject F₁ (c₁.sideWord d.slid true)) :
    StringNet.PlanarWords.IsPlanar ((d.midBlocks φ ψ b y).map Block.word) := by
  let others : List (List (TangleEnd (Fin n₁))) :=
    c₁.sideWord d.slid true :: renameEnds d.long (c.sideWord d.over false) ::
      d.rest.flatMap fun i =>
        [renameEnds d.long (c.sideWord i true), renameEnds d.long (c.sideWord i false)]
  have hp : c₁.sideWords.Perm (reverseEnds (reverseEnds d.innerWord) ::
      (renameEnds d.long (c.sideWord d.slid false) ++ reverseEnds d.innerWord) :: others) := by
    refine (d.perm_rest.flatMap_right _).trans ?_
    have hrest : (d.rest.flatMap fun i => [c₁.sideWord i true, c₁.sideWord i false]) =
        d.rest.flatMap fun i =>
          [renameEnds d.long (c.sideWord i true), renameEnds d.long (c.sideWord i false)] :=
      List.flatMap_congr fun i hi => by
        obtain ⟨h₁, h₂⟩ := d.ne_of_mem_rest hi
        rw [d.sideWord_false_of_ne h h₁, d.sideWord_of_ne h h₁ true fun _ => h₂]; rfl
    simp only [List.flatMap_cons, hrest, d.sideWord_over_true h,
      d.sideWord_false_of_ne h d.slid_ne_over.symm, d.sideWord_slid_false h,
      TuraevViro.reverseEnds_reverseEnds, others, List.cons_append, List.nil_append]
    refine ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)).trans ?_
    exact List.Perm.swap _ _ _
  refine (StringNet.PlanarWords.IsPlanar.contract (h₁.perm hp)).perm ?_
  simp only [others, midBlocks, keptBlocks, restBlocks, List.map_append, List.map_cons,
    List.map_flatMap, List.map_nil, Block.rename, Block.relabel, List.cons_append]
  exact ((List.Perm.swap _ _ _).trans (List.perm_append_comm (l₁ := [_, _])))

omit [MonoidalPreadditive C] [Preadditive C] [PivotalCategory C] in
/-- The blocks of the sides with those of the two circles of the slide first. -/
theorem sideBlocks_perm {m : ℕ} (e : CrossingCode g g' m) {G : Fin m → C}
    (x : ∀ i, 𝟙_ C ⟶ endsObject G (e.sideWord i false))
    (y : ∀ i, 𝟙_ C ⟶ endsObject G (e.sideWord i true)) :
    (e.sideBlocks x y).Perm (⟨_, y d.slid⟩ :: ⟨_, x d.slid⟩ :: ⟨_, y d.over⟩ :: ⟨_, x d.over⟩ ::
      d.rest.flatMap fun i => [⟨_, y i⟩, ⟨_, x i⟩]) :=
  (d.perm_rest.flatMap_right _).trans (.refl _)

omit [MonoidalPreadditive C] [Preadditive C] [PivotalCategory C] in
/-- A renamed block keeps its vector. -/
private theorem rename_heq {κ : Type} {π : κ → Fin n₁} (B : Block (F₁ ∘ π)) :
    HEq (B.rename F₁ π).vector B.vector :=
  comp_eqToHom_heq ..

include h in
/-- Closing the short segments keeps the scalar. -/
theorem scalarValue_midBlocks_contractTail (h₁ : c₁.IsPlanar)
    (x : ∀ i, 𝟙_ C ⟶ endsObject F₁ (c₁.sideWord i false))
    (y : ∀ i, 𝟙_ C ⟶ endsObject F₁ (c₁.sideWord i true))
    (hx : ∀ i, i ≠ d.slid → HEq (x i) (φ i))
    (hy : ∀ i ∈ d.rest, HEq (y i) (ψ i))
    {t : 𝟙_ C ⟶ endsObject F₁
      (renameEnds d.long (c.sideWord d.slid false) ++ reverseEnds d.innerWord)}
    (ht : HEq t (x d.slid))
    {e : 𝟙_ C ⟶ endsObject F₁ (reverseEnds (reverseEnds d.innerWord))}
    (he : HEq e (y d.over)) :
    Block.scalarValue k (d.midBlocks φ ψ (contractTail F₁ t e) (y d.slid)) =
      Block.scalarValue k (c₁.sideBlocks x y) := by
  have hs := d.isSlide.isSimple h
  have hrest : (d.rest.flatMap fun i => [(⟨_, y i⟩ : Block F₁), ⟨_, x i⟩]) =
      d.restBlocks φ ψ := List.flatMap_congr fun i hi => by
    obtain ⟨h₁, h₂⟩ := d.ne_of_mem_rest hi
    refine congrArg₂ List.cons (Block.ext' (d.sideWord_of_ne h h₁ true fun _ => h₂)
      ((hy i hi).trans (rename_heq (F₁ := F₁) ⟨_, ψ i⟩).symm)) ?_
    exact congrArg₂ List.cons (Block.ext' (d.sideWord_false_of_ne h h₁)
      ((hx i h₁).trans (rename_heq (F₁ := F₁) ⟨_, φ i⟩).symm)) rfl
  have ho : (⟨_, x d.over⟩ : Block F₁) = (⟨_, φ d.over⟩ : Block (F₁ ∘ d.long)).rename F₁ d.long :=
    Block.ext' (d.sideWord_false_of_ne h d.slid_ne_over.symm)
      ((hx _ d.slid_ne_over.symm).trans (rename_heq (F₁ := F₁) ⟨_, φ d.over⟩).symm)
  have hp := d.sideBlocks_perm c₁ x y
  rw [hrest, ho] at hp
  have ht' : (⟨_, t⟩ : Block F₁) = ⟨_, x d.slid⟩ :=
    Block.ext' (d.sideWord_slid_false h).symm ht
  have he' : (⟨_, e⟩ : Block F₁) = ⟨_, y d.over⟩ :=
    Block.ext' ((TuraevViro.reverseEnds_reverseEnds _).trans (d.sideWord_over_true h).symm) he
  obtain ⟨z, hz⟩ := Block.exists_evaluates _
    (d.isPlanar_midBlocks h φ ψ h₁ (contractTail F₁ t e) (y d.slid))
  have hz₁ : Block.Evaluates (c₁.sideBlocks x y) z := by
    have := Block.fills_contractTail k t e (d.keptBlocks φ ψ ++ [⟨_, y d.slid⟩]) z
      (by simpa [midBlocks] using hz)
    rw [he', ht'] at this
    refine .similar (.of_perm (hp.trans ?_)) this
    simp only [keptBlocks]
    refine List.Perm.trans ?_ (List.Perm.of_eq (List.append_assoc _ [_] _).symm)
    refine List.Perm.trans ?_ (List.perm_append_comm (l₁ := [_, _, _]))
    exact (List.Perm.swap _ _ _).cons _
  rw [Block.scalarValue_eq k (hs.nodup_darts_sideBlocks x y) hz₁, Block.scalarValue_eq k ?_ hz]
  have := (d.isPlanar_midBlocks h φ ψ h₁ (contractTail F₁ t e) (y d.slid)).nodup
  rwa [← List.flatMap_def] at this

include h in
/-- A vector beside that of the circle slid over is the pair of them. -/
theorem scalarValue_midBlocks_sideBySide (hc : c.IsPlanar) (h₁ : c₁.IsPlanar)
    {b : 𝟙_ C ⟶ endsObject F₁ (renameEnds d.long (c.sideWord d.slid false))}
    (hb : HEq b (φ d.slid))
    {e : 𝟙_ C ⟶ endsObject F₁ (renameEnds d.long (c.sideWord d.over true))}
    (he : HEq e (ψ d.over))
    {a : 𝟙_ C ⟶ endsObject F₁ (renameEnds d.long (c.sideWord d.slid true))}
    (ha : HEq a (ψ d.slid))
    {s : 𝟙_ C ⟶ endsObject F₁ (c₁.sideWord d.slid true)} (hs : HEq s (sideBySide F₁ e a)) :
    Block.scalarValue k (d.midBlocks φ ψ b s) = Block.scalarValue k (c.sideBlocks φ ψ) := by
  obtain ⟨z, hz⟩ := Block.exists_evaluates _ (d.isPlanar_midBlocks h φ ψ h₁ b s)
  obtain ⟨z₀, hz₀⟩ := hc.exists_evaluates φ ψ
  have hr := hz₀.rename (F := F₁) (g := d.long)
  have hn : (Block.darts ((c.sideBlocks φ ψ).map (Block.rename F₁ d.long))).Nodup := by
    have := (h.nodup_darts_sideBlocks φ ψ).map (f := renameEnd d.long) fun a b hab => by
      simp only [Prod.mk.injEq] at hab
      exact Prod.ext (d.long_injective hab.1) hab.2
    simpa [Block.darts, List.map_flatMap, List.flatMap_map, Block.rename, Block.relabel] using this
  have hs' : (⟨_, s⟩ : Block F₁) = ⟨_, sideBySide F₁ e a⟩ :=
    Block.ext' (d.sideWord_slid_true h) hs
  have hperm := (d.sideBlocks_perm c φ ψ).map (Block.rename F₁ d.long)
  have hz' : Block.Evaluates ((c.sideBlocks φ ψ).map (Block.rename F₁ d.long)) z := by
    rw [midBlocks, hs'] at hz
    have := Block.fills_sideBySide k e a
      (d.keptBlocks φ ψ ++ [⟨_, b⟩]) z (.similar (.of_perm (by
        simp only [List.append_assoc, List.cons_append, List.nil_append]
        exact (List.Perm.swap _ _ _).append_left _)) hz)
    refine .similar (.of_perm (hperm.trans ?_)) this
    simp only [List.map_cons, List.map_flatMap, List.map_nil, keptBlocks, restBlocks]
    rw [← (Block.ext' rfl (ha.trans (rename_heq (F₁ := F₁) ⟨_, ψ d.slid⟩).symm) :
        (⟨_, a⟩ : Block F₁) = (⟨_, ψ d.slid⟩ : Block (F₁ ∘ d.long)).rename F₁ d.long),
      ← (Block.ext' rfl (he.trans (rename_heq (F₁ := F₁) ⟨_, ψ d.over⟩).symm) :
        (⟨_, e⟩ : Block F₁) = (⟨_, ψ d.over⟩ : Block (F₁ ∘ d.long)).rename F₁ d.long),
      ← (Block.ext' rfl (hb.trans (rename_heq (F₁ := F₁) ⟨_, φ d.slid⟩).symm) :
        (⟨_, b⟩ : Block F₁) = (⟨_, φ d.slid⟩ : Block (F₁ ∘ d.long)).rename F₁ d.long)]
    refine List.Perm.trans ?_ (List.Perm.of_eq (List.append_assoc _ [_] _).symm)
    refine List.Perm.trans ?_ (List.perm_append_comm (l₁ := [_, _, _]))
    exact List.Perm.swap _ _ _
  rw [Block.scalarValue_eq k ?_ hz, Block.scalarValue_eq k (h.nodup_darts_sideBlocks φ ψ) hz₀,
    Block.Evaluates.unique hn hz' hr]
  have := (d.isPlanar_midBlocks h φ ψ h₁ b s).nodup
  rwa [← List.flatMap_def] at this

include h in
/-- The scalar left when the short segments are closed is bilinear. -/
theorem exists_bilinear_midBlocks (h₁ : c₁.IsPlanar) :
    ∃ Φ : (𝟙_ C ⟶ endsObject F₁ (renameEnds d.long (c.sideWord d.slid false))) →ₗ[k]
        (𝟙_ C ⟶ endsObject F₁ (c₁.sideWord d.slid true)) →ₗ[k] k,
      ∀ b y, Φ b y = Block.scalarValue k (d.midBlocks φ ψ b y) := by
  have hn : ∀ b y, (Block.darts (d.midBlocks φ ψ b y)).Nodup := fun b y => by
    have := (d.isPlanar_midBlocks h φ ψ h₁ b y).nodup
    rwa [← List.flatMap_def] at this
  have l₁ : ∀ (p q : k) b b' y, Block.scalarValue k (d.midBlocks φ ψ (p • b + q • b') y) =
      p * Block.scalarValue k (d.midBlocks φ ψ b y) +
        q * Block.scalarValue k (d.midBlocks φ ψ b' y) := fun p q b b' y => by
    have e : ∀ χ, d.keptBlocks φ ψ ++ [⟨_, y⟩] ++ [⟨_, χ⟩] = d.midBlocks φ ψ χ y :=
      fun χ => List.append_assoc ..
    have := Block.scalarValue_linear_comb k (d.keptBlocks φ ψ ++ [⟨_, y⟩]) [] _
      (fun χ => (e χ).symm ▸ hn χ y) p q b b'
    simpa only [e] using this
  have l₂ : ∀ (p q : k) b y y', Block.scalarValue k (d.midBlocks φ ψ b (p • y + q • y')) =
      p * Block.scalarValue k (d.midBlocks φ ψ b y) +
        q * Block.scalarValue k (d.midBlocks φ ψ b y') := fun p q b y y' =>
    Block.scalarValue_linear_comb k (d.keptBlocks φ ψ) [⟨_, b⟩] _ (fun χ => hn b χ) p q y y'
  exact ⟨LinearMap.mk₂ k (fun b y => Block.scalarValue k (d.midBlocks φ ψ b y))
    (fun b b' y => by simpa using l₁ 1 1 b b' y) (fun a b y => by simpa using l₁ a 0 b b y)
    (fun b y y' => by simpa using l₂ 1 1 b y y') (fun a b y => by simpa using l₂ a 0 b y y),
    fun _ _ => rfl⟩

include h in
/-- The term of a colouring is unchanged by the slide. -/
theorem colouredTerm_eq (hc : c.IsPlanar) (h₁ : c₁.IsPlanar) :
    c₁.colouredTerm k hF₁ = c.colouredTerm k (d.colour_long_nextUpper h hF₁) := by
  have hF := d.colour_long_nextUpper h hF₁
  have hs := d.isSlide.isSimple h
  have eR : ∀ i, i ≠ d.slid → endsObject (F₁ ∘ d.long) (c.sideWord i false) =
      endsObject F₁ (c₁.sideWord i false) := fun i hi =>
    (StringNet.endsObject_renameEnds F₁ d.long _).symm.trans
      (congrArg (endsObject F₁) (d.sideWord_false_of_ne h hi).symm)
  have eL : ∀ i, i ≠ d.slid → endsObject (F₁ ∘ d.long) (c.sideWord i true) =
      endsObject F₁ (c₁.sideWord i true) := fun i hi =>
    (tensorList_congr (d.map_endObject_left h hF hF₁ hi)).symm
  let Φ₀ := fun i (hi : i ≠ d.slid) => Linear.homCongr k (Iso.refl (𝟙_ C)) (eqToIso (eR i hi))
  let Ψ₀ := fun i (hi : i ≠ d.slid) => Linear.homCongr k (Iso.refl (𝟙_ C)) (eqToIso (eL i hi))
  have hΦ₀ : ∀ i hi f, HEq (Φ₀ i hi f) f := fun i hi f => by
    simp only [Φ₀, Linear.homCongr_apply, Iso.refl_inv, eqToIso.hom, Category.id_comp]
    exact comp_eqToHom_heq ..
  have hΨ₀ : ∀ i hi f, HEq (Ψ₀ i hi f) f := fun i hi f => by
    simp only [Ψ₀, Linear.homCongr_apply, Iso.refl_inv, eqToIso.hom, Category.id_comp]
    exact comp_eqToHom_heq ..
  refine pairingContraction_congr_except (c.sidePairing k hF) (c.sidePairing_flip_bijective hF)
    (c₁.sidePairing k hF₁) (c₁.sidePairing_flip_bijective hF₁) d.slid Φ₀ Ψ₀
    (fun i hi x y => ?_) (h.scalarMap k) (hs.scalarMap k) fun x y x' y' hx' hy' => ?_
  · let w := renameEnds d.long (c.sideWord i false)
    have hw : endsObject F₁ w = endsObject (F₁ ∘ d.long) (c.sideWord i false) :=
      StringNet.endsObject_renameEnds F₁ d.long _
    have hw' : endsObject (F₁ ∘ d.long) (c.sideWord i true) = endsObject F₁ (reverseEnds w) :=
      (c.endsObject_sideWord_true hF i).trans ((StringNet.endsObject_renameEnds F₁
          d.long _).symm.trans
        (congrArg (endsObject F₁) (TuraevViro.reverseEnds_map_mapEnd d.long _).symm))
    show TuraevViro.statePairing F₁ k _ _ (_ ≫ eqToHom _) =
      TuraevViro.statePairing (F₁ ∘ d.long) k _ _ (_ ≫ eqToHom _)
    rw [← TuraevViro.statePairing_renameEnds F₁ d.long k _
      (φ' := x ≫ eqToHom hw.symm) (comp_eqToHom_heq ..)
      (ψ' := y ≫ eqToHom hw') ((comp_eqToHom_heq ..).trans (comp_eqToHom_heq ..).symm)]
    exact TuraevViro.statePairing_congr_word k (d.sideWord_false_of_ne h hi)
      ((hΦ₀ i hi x).trans (comp_eqToHom_heq ..).symm)
      ((comp_eqToHom_heq ..).trans ((hΨ₀ i hi y).trans (comp_eqToHom_heq ..).symm))
  · -- the sums at the slid circle
    have hx : ∀ i, i ≠ d.slid → HEq (x' i) (x i) := fun i hi => hx' i hi ▸ hΦ₀ i hi (x i)
    have hy : ∀ i, i ≠ d.slid → HEq (y' i) (y i) := fun i hi => hy' i hi ▸ hΨ₀ i hi (y i)
    have ho := d.slid_ne_over.symm
    let R := renameEnds d.long (c.sideWord d.slid false)
    let m := reverseEnds d.innerWord
    have hobjR := StringNet.endsObject_renameEnds F₁ d.long (c.sideWord d.slid false)
    let e : 𝟙_ C ⟶ endsObject F₁ (reverseEnds m) := y' d.over ≫ eqToHom (congrArg (endsObject F₁)
      ((d.sideWord_over_true h).trans (TuraevViro.reverseEnds_reverseEnds _).symm))
    let e₂ : 𝟙_ C ⟶ endsObject F₁ (renameEnds d.long (c.sideWord d.over true)) :=
      y d.over ≫ eqToHom (StringNet.endsObject_renameEnds F₁ d.long _).symm
    have he₂ : HEq e e₂ :=
      (comp_eqToHom_heq ..).trans ((hy _ ho).trans (comp_eqToHom_heq ..).symm)
    obtain ⟨T, hT⟩ : ∃ T : (𝟙_ C ⟶ endsObject F₁ (c₁.sideWord d.slid false)) →ₗ[k]
        (𝟙_ C ⟶ endsObject F₁ R), ∀ f, T f = contractTail F₁ (l := R) (m := m)
          (f ≫ eqToHom (congrArg (endsObject F₁) (d.sideWord_slid_false h))) e :=
      ⟨{  toFun := fun f => contractTail F₁ (l := R) (m := m)
            (f ≫ eqToHom (congrArg (endsObject F₁) (d.sideWord_slid_false h))) e
          map_add' := fun f f' => by simp [contractTail, Preadditive.add_comp]
          map_smul' := fun a f => by simp [contractTail] }, fun _ => rfl⟩
    have hobjL := StringNet.endsObject_renameEnds F₁ d.long (c.sideWord d.slid true)
    obtain ⟨S, hS⟩ : ∃ S : (𝟙_ C ⟶ endsObject (F₁ ∘ d.long) (c.sideWord d.slid true)) →ₗ[k]
        (𝟙_ C ⟶ endsObject F₁ (c₁.sideWord d.slid true)),
        ∀ f, HEq (S f) (sideBySide F₁ e₂ (f ≫ eqToHom hobjL.symm)) := by
      refine ⟨{
          toFun := fun f => sideBySide F₁ e₂ (f ≫ eqToHom hobjL.symm) ≫
            eqToHom (congrArg (endsObject F₁) (d.sideWord_slid_true h).symm)
          map_add' := fun f f' => ?_
          map_smul' := fun a f => ?_ }, fun f => comp_eqToHom_heq ..⟩
      · simp [TuraevViro.sideBySide_eq, Preadditive.add_comp, MonoidalPreadditive.whiskerLeft_add,
          Preadditive.comp_add]
      · simp [TuraevViro.sideBySide_eq, MonoidalLinear.whiskerLeft_smul]
    obtain ⟨G, hG⟩ := d.exists_bilinear_midBlocks k h x y h₁
    let castR : (𝟙_ C ⟶ endsObject F₁ R) ≃ₗ[k]
        (𝟙_ C ⟶ endsObject (F₁ ∘ d.long) (c.sideWord d.slid false)) :=
      Linear.homCongr k (Iso.refl (𝟙_ C)) (eqToIso hobjR)
    have hcast : ∀ f, HEq (castR f) f := fun f => by
      simp only [castR, Linear.homCongr_apply, Iso.refl_inv, eqToIso.hom, Category.id_comp]
      exact comp_eqToHom_heq ..
    have hcast' : ∀ f, HEq (castR.symm f) f := fun f => by
      simpa using (hcast (castR.symm f)).symm
    refine Eq.trans ?_ ((sum_pairingDualBasis_adjoint (c₁.sidePairing k hF₁ d.slid)
      (c₁.sidePairing_flip_bijective hF₁ d.slid) (c.sidePairing k hF d.slid)
      (c.sidePairing_flip_bijective hF d.slid) (castR.toLinearMap ∘ₗ T) S (fun f f' => ?_)
      (G ∘ₗ castR.symm.toLinearMap) (Module.finBasis k _) (Module.finBasis k _)).trans ?_)
    · refine Finset.sum_congr rfl fun a _ => ?_
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply, hG, hT, IsSimple.scalarMap_apply]
      exact (d.scalarValue_midBlocks_contractTail k h x y h₁
        (t := _ ≫ eqToHom (congrArg (endsObject F₁) (d.sideWord_slid_false h))) (e := e)
        (x := Function.update x' d.slid _) (y := Function.update y' d.slid _)
        (fun i hi => by rw [Function.update_of_ne hi]; exact hx i hi)
        (fun i hi => by
          rw [Function.update_of_ne (d.ne_of_mem_rest hi).1]; exact hy i (d.ne_of_mem_rest hi).1)
        (by rw [Function.update_self]; exact comp_eqToHom_heq ..)
        (by rw [Function.update_of_ne ho]; exact comp_eqToHom_heq ..)).symm.trans
          (by rw [Function.update_self])
    · -- the two maps are adjoint
      have hrevR : reverseEnds R = renameEnds d.long (reverseEnds (c.sideWord d.slid false)) :=
        TuraevViro.reverseEnds_map_mapEnd d.long _
      have hl : endsObject F₁ (reverseEnds R) =
          endsObject (F₁ ∘ d.long) (c.sideWord d.slid true) := by
        rw [hrevR, StringNet.endsObject_renameEnds F₁ d.long, c.endsObject_sideWord_true hF]
      let ψ' : 𝟙_ C ⟶ endsObject F₁ (reverseEnds R) := f' ≫ eqToHom hl.symm
      have hright : c.sidePairing k hF d.slid ((castR.toLinearMap ∘ₗ T) f) f' =
          TuraevViro.statePairing F₁ k R (contractTail F₁ (l := R) (m := m)
            (f ≫ eqToHom (congrArg (endsObject F₁) (d.sideWord_slid_false h))) e) ψ' := by
        rw [← hT f]
        exact (TuraevViro.statePairing_renameEnds F₁ d.long k _ (hcast (T f)).symm
          ((comp_eqToHom_heq ..).trans (comp_eqToHom_heq ..).symm)).symm
      rw [hright, ← TuraevViro.statePairing_append]
      refine TuraevViro.statePairing_congr_word k (d.sideWord_slid_false h)
        (comp_eqToHom_heq ..).symm ((comp_eqToHom_heq ..).trans ((hS f').trans ?_))
      refine HEq.trans ?_ (comp_eqToHom_heq ..).symm
      refine TuraevViro.sideBySide_congr ?_ ?_ he₂.symm
        ((comp_eqToHom_heq ..).trans (comp_eqToHom_heq ..).symm)
      · rw [map_endObject_renameEnds, ← d.map_endObject_left h hF hF₁ ho,
          d.sideWord_over_true h, TuraevViro.reverseEnds_reverseEnds]
      · rw [map_endObject_renameEnds, hrevR, map_endObject_renameEnds,
            map_endObject_reverseEnds_sideWord hF]
    · refine Finset.sum_congr rfl fun a _ => ?_
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, hG,
        IsSimple.scalarMap_apply]
      have hu : ∀ f f', d.midBlocks x y f f' = d.midBlocks
          (Function.update x d.slid (Module.finBasis k _ a))
          (Function.update y d.slid (pairingDualBasis (c.sidePairing k hF d.slid)
            (c.sidePairing_flip_bijective hF d.slid) (Module.finBasis k _) a)) f f' :=
                fun f f' => by
        simp only [midBlocks, keptBlocks, restBlocks, Function.update_of_ne ho]
        refine congrArg (fun l => _ :: l ++ _) (List.flatMap_congr fun i hi => ?_)
        simp only [Function.update_of_ne (d.ne_of_mem_rest hi).1]
      rw [hu]
      exact d.scalarValue_midBlocks_sideBySide k h _ _ hc h₁
        (by rw [Function.update_self]; exact hcast' _)
        (by rw [Function.update_of_ne ho]; exact comp_eqToHom_heq ..)
        (by rw [Function.update_self]; exact comp_eqToHom_heq ..) (hS _)

end SlideData

end CrossingCode

end Canon
