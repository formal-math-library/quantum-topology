import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.SwitchValues
import Canon.TangleGeneral.Values.Proofs.Pointed.AlignedFibre
import Canon.TangleGeneral.Values.Proofs.Pointed.CubeWithin

/-!
# The cube over the corner among switched faces

A face of the boundary of the corner stays at the second index of time, avoids it or is constant
in the first direction, and one of the base avoids it or is constant there.  So the cube over the
boundary consists of switched faces, with the sides over the base among the empty ones.

## Main definitions

* `TangleGeneral.DimensionOne.cornerPart`: the base in the boundary of the corner.
* `TangleGeneral.DimensionOne.cornerToSwitch`: **the cube over the boundary, as switched faces.**
-/

open CategoryTheory Simplicial Opposite Limits
open CobordismLow (Local.pairIndex Local.cornerBoundary)
open Canon (mapSpace)
open TangleGeneral.Values (IsConstant cube cubeSides cubeCorep planeIndex shape cornerBase
  labelledFace mem_labelledFace_iff zero_mem_labelledFace)

noncomputable section

namespace TangleGeneral.DimensionOne

/-- A face takes a value in a direction. -/
abbrev HasValue {N : ℕ} {K : Fin N → SimplexCategory} {d : (Fin N → SimplexCategory)ᵒᵖ}
    (f : op K ⟶ d) (i : Fin N) (v : ℕ) : Prop :=
  ∃ q, ((f.unop i).toOrderHom q : ℕ) = v

/-- The last two entries of a face of a cube over a part are those of a face of the part, and a
face of the sides has an earlier constant entry or is over a face of the smaller part. -/
theorem exists_cube_face (j : ℕ) {K : Fin 2 → SimplexCategory}
    (T : Local.Sub (mapSpace.corep (op K))) (S : Local.Sub T.toDiagram) :
    ∀ {d : (Fin (j + 2) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
      (z : (((cube j).obj T.toDiagram).obj d).obj l),
      let f : op ((planeIndex j).obj K) ⟶ d :=
        ((cubeCorep j K).hom.app d).app l ((((cube j).map T.ι).app d).app l z)
      ∃ (d' : (Fin 2 → SimplexCategory)ᵒᵖ) (g : (T.toDiagram.obj d').obj l),
        (∀ (r : Fin 2) (v : ℕ), HasValue f ⟨j + r, by omega⟩ v ↔
          HasValue (g.1 : op K ⟶ d') r v) ∧
        ((cubeSides j S).Mem z →
          (∃ i : Fin (j + 2), (i : ℕ) < j ∧ IsConstant (f.unop i)) ∨ S.Mem g) := by
  induction j with
  | zero =>
    intro d l z
    refine ⟨d, z, fun r v ↦ ?_, Or.inr⟩
    rw [show (⟨0 + r, _⟩ : Fin 2) = r from Fin.ext (Nat.zero_add _)]
    rfl
  | succ j ih =>
    intro d l z
    obtain ⟨d', g, hv, hs⟩ := ih (d := (Values.tailPart (j + 2)).obj d) z.2
    refine ⟨d', g, fun r v ↦ ?_, fun h ↦ ?_⟩
    · rw [show (⟨j + 1 + r, _⟩ : Fin (j + 1 + 2)) = Fin.succ ⟨j + r, by omega⟩ from
        Fin.ext (by simp; omega)]
      exact hv r v
    · rcases h with h | h
      · exact Or.inl ⟨0, Nat.succ_pos _, h⟩
      · exact (hs h).imp (fun ⟨i, hi, h⟩ ↦ ⟨i.succ, Nat.succ_lt_succ hi, h⟩) id

/-- The base in the boundary of the corner. -/
abbrev cornerPart : Local.Sub (shape Local.cornerBoundary).toDiagram :=
  Local.Sub.preimage (shape Local.cornerBoundary).ι (shape cornerBase)

variable {J : (Fin 2 → SimplexCategory)ᵒᵖ}

/-- A face of the boundary of the corner stays at the second index, avoids it or is constant in
the first direction. -/
theorem on_or_off_or_constant {g : op Local.pairIndex ⟶ J}
    (hg : labelledFace g ∈ Local.cornerBoundary) :
    (∀ v, HasValue g 1 v → v = 1) ∨ ¬HasValue g 1 1 ∨
      ∀ v w, HasValue g 0 v → HasValue g 0 w → v = w := by
  obtain ⟨⟨⟨ha, hb⟩, h2⟩, h13⟩ := hg
  have hm : ∀ i v, HasValue g i v → ∃ x ∈ (labelledFace g).1 i, (x : ℕ) = v :=
    fun i v ⟨q, hq⟩ ↦ ⟨_, (mem_labelledFace_iff g i _).2 ⟨q, rfl⟩, hq⟩
  rcases (by decide : ∀ a : Finset (Fin 4), ∀ b : Finset (Fin 3), a ⊆ {1, 2, 3} → b ⊆ {0, 1} →
      ¬({2} ⊆ a ∧ {0} ⊆ b) → ¬({1, 3} ⊆ a ∧ {0, 1} ⊆ b) →
      b ⊆ {1} ∨ (1 : Fin 3) ∉ b ∨ a.card ≤ 1)
    _ _ ha hb (fun h ↦ h2 ⟨zero_mem_labelledFace g, h⟩)
      (fun h ↦ h13 ⟨zero_mem_labelledFace g, h⟩) with h | h | h
  · refine Or.inl fun v hv ↦ ?_
    obtain ⟨x, hx, rfl⟩ := hm 1 v hv
    exact congrArg Fin.val (Finset.mem_singleton.1 (h hx))
  · refine Or.inr (Or.inl fun ⟨q, hq⟩ ↦ h ((mem_labelledFace_iff g 1 _).2 ⟨q, Fin.ext hq⟩))
  · refine Or.inr (Or.inr fun v w hv hw ↦ ?_)
    obtain ⟨x, hx, rfl⟩ := hm 0 v hv
    obtain ⟨y, hy, rfl⟩ := hm 0 w hw
    exact congrArg Fin.val (Finset.card_le_one.1 h x hx y hy)

/-- A face of the base avoids the second index or is constant in the first direction. -/
theorem off_or_constant {g : op Local.pairIndex ⟶ J} (hg : labelledFace g ∈ cornerBase) :
    ¬HasValue g 1 1 ∨ ∀ v w, HasValue g 0 v → HasValue g 0 w → v = w := by
  obtain ⟨⟨⟨⟨⟨⟨ha, hb⟩, h2⟩, -⟩, h13⟩, h23⟩, -, h12⟩ := hg
  have hm : ∀ v, HasValue g 0 v → ∃ x ∈ (labelledFace g).1 0, (x : ℕ) = v :=
    fun v ⟨q, hq⟩ ↦ ⟨_, (mem_labelledFace_iff g 0 _).2 ⟨q, rfl⟩, hq⟩
  rcases (by decide : ∀ a : Finset (Fin 4), ∀ b : Finset (Fin 3), a ⊆ {1, 2, 3} → b ⊆ {0, 1} →
      ¬({2} ⊆ a ∧ {0} ⊆ b) → ¬({1, 3} ⊆ a ∧ {1} ⊆ b) → ¬({2, 3} ⊆ a ∧ {1} ⊆ b) →
      ¬({1, 2} ⊆ a ∧ {1} ⊆ b) → (1 : Fin 3) ∉ b ∨ a.card ≤ 1)
    _ _ ha hb (fun h ↦ h2 ⟨zero_mem_labelledFace g, h⟩)
      (fun h ↦ h13 ⟨zero_mem_labelledFace g, h⟩) (fun h ↦ h23 ⟨zero_mem_labelledFace g, h⟩)
      (fun h ↦ h12 ⟨zero_mem_labelledFace g, h⟩) with h | h
  · exact Or.inl fun ⟨q, hq⟩ ↦ h ((mem_labelledFace_iff g 1 _).2 ⟨q, Fin.ext hq⟩)
  · refine Or.inr fun v w hv hw ↦ ?_
    obtain ⟨x, hx, rfl⟩ := hm v hv
    obtain ⟨y, hy, rfl⟩ := hm w hw
    exact congrArg Fin.val (Finset.card_le_one.1 h x hx y hy)

/-- An entry which takes one value is constant. -/
theorem isConstant_of_hasValue {N : ℕ} {K : Fin N → SimplexCategory}
    {d : (Fin N → SimplexCategory)ᵒᵖ} (f : op K ⟶ d) (i : Fin N)
    (h : ∀ v w, HasValue f i v → HasValue f i w → v = w) : IsConstant (f.unop i) :=
  fun p q ↦ Fin.ext (h _ _ ⟨p, rfl⟩ ⟨q, rfl⟩)

variable {j : ℕ}

/-- The cube over the boundary of the corner consists of switched faces. -/
theorem cube_corner_mem {d : (Fin (j + 2) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (z : (((cube j).obj (shape Local.cornerBoundary).toDiagram).obj d).obj l) :
    (switchPart (k := j + 1) ((planeIndex j).obj Local.pairIndex)).Mem
      (((cubeCorep j Local.pairIndex).hom.app d).app l
        ((((cube j).map (shape Local.cornerBoundary).ι).app d).app l z)) := by
  obtain ⟨d', g, hv, -⟩ := exists_cube_face j (shape Local.cornerBoundary) cornerPart z
  rcases on_or_off_or_constant g.2 with h | h | h
  · exact Or.inl fun q ↦ h _ ((hv 1 _).1 ⟨q, rfl⟩)
  · exact Or.inr (Or.inl fun q hq ↦ h ((hv 1 1).1 ⟨q, hq⟩))
  · exact Or.inr (Or.inr ⟨⟨j, Nat.lt_succ_self j⟩, isConstant_of_hasValue _ ⟨j, by omega⟩
      fun v w a b ↦ h v w ((hv 0 v).1 a) ((hv 0 w).1 b)⟩)

/-- **The cube over the boundary of the corner, as switched faces.** -/
def cornerToSwitch (j : ℕ) :
    (cube j).obj (shape Local.cornerBoundary).toDiagram ⟶
      (switchPart (k := j + 1) ((planeIndex j).obj Local.pairIndex)).toDiagram :=
  Local.Sub.lift ((cube j).map (shape Local.cornerBoundary).ι ≫
    (cubeCorep j Local.pairIndex).hom) _ fun z ↦ cube_corner_mem z

/-- The sides over the base are empty switched faces. -/
theorem cornerToSwitch_mem {d : (Fin (j + 2) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (z : (((cube j).obj (shape Local.cornerBoundary).toDiagram).obj d).obj l)
    (hz : (cubeSides j cornerPart).Mem z) :
    (switchEmpty (k := j + 1) ((planeIndex j).obj Local.pairIndex)).Mem
      (((cornerToSwitch j).app d).app l z) := by
  obtain ⟨d', g, hv, hs⟩ := exists_cube_face j (shape Local.cornerBoundary) cornerPart z
  rcases hs hz with ⟨i, hi, h⟩ | h
  · exact Or.inr ⟨⟨i, hi.trans (Nat.lt_succ_self j)⟩, h⟩
  · rcases off_or_constant h with h | h
    · exact Or.inl fun q hq ↦ h ((hv 1 1).1 ⟨q, hq⟩)
    · exact Or.inr ⟨⟨j, Nat.lt_succ_self j⟩, isConstant_of_hasValue _ ⟨j, by omega⟩
        fun v w a b ↦ h v w ((hv 0 v).1 a) ((hv 0 w).1 b)⟩

end TangleGeneral.DimensionOne
