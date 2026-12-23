/-
Markings of a chain from markings of two consecutive parts.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.SimplexChain

/-!
# Markings are determined by consecutive parts

A chain is coherent when its comparisons are compatible with associators and unitors; the chain
of a pointed simplex is. A marking of a coherent chain is the same as markings of its parts up to
and from one index, as composites of pointings are associative and unital.

## Main definitions and results

* `BraidedDualizability.FFT.ChainData.IsCoherent`, `PointedSimplex.isCoherent_chain`
* `BraidedDualizability.FFT.ChainData.bijective_front_back`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

namespace BraidedDualizability.FFT

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {n : ℕ}

namespace ChainData

/-- The comparisons of a chain are compatible with associators and unitors. -/
structure IsCoherent (P : ChainData h n) : Prop where
  assoc : ∀ i j l m hij hjl hlm,
    horCell (P.comp i j l hij hjl).hom (𝟙 (P.arr l m hlm).point) ≫
        (P.comp i l m (le_trans hij hjl) hlm).hom =
      (assocIso _ _ _).hom ≫ horCell (𝟙 (P.arr i j hij).point) (P.comp j l m hjl hlm).hom ≫
        (P.comp i j m hij (le_trans hjl hlm)).hom
  unit_left : ∀ i l hil, horCell (P.unit i).hom (𝟙 (P.arr i l hil).point) ≫
    (P.comp i i l le_rfl hil).hom = (leftUnitorIso _).hom
  unit_right : ∀ i l hil, horCell (𝟙 (P.arr i l hil).point) (P.unit l).hom ≫
    (P.comp i l l hil le_rfl).hom = (rightUnitorIso _).hom

end ChainData

section Coherence

variable {a b c d : MarkedBicat h} {ω : levelPoint W n} {i j l m : Fin (n + 1)}
  {f : MarkedArr h a b} {g : MarkedArr h b c} {k : MarkedArr h c d} {x : MarkedArr h a c}
  {y : MarkedArr h b d} (α : h.isPinned.Cell (edgeOf W ω i j) f.edge)
  (β : h.isPinned.Cell (edgeOf W ω j l) g.edge) (γ : h.isPinned.Cell (edgeOf W ω l m) k.edge)

/-- Inverse brackets of one simplex are compatible with the associator. -/
theorem inv_bracket_assoc {hij : i ≤ j} {hjl : j ≤ l} {hlm : l ≤ m}
    (u : h.isPinned.Cell (edgeOf W ω i l) x.edge) (v : h.isPinned.Cell (edgeOf W ω j m) y.edge)
    [IsIso α] [IsIso β] [IsIso γ] {x_1 : IsIso (bracket hij hjl α β)}
    {x_2 : IsIso (bracket hjl hlm β γ)} {x_3 : IsIso (bracket (hij.trans hjl) hlm u γ)}
    {x_4 : IsIso (bracket hij (hjl.trans hlm) α v)} :
    horCell (inv (bracket hij hjl α β) ≫ u) (𝟙 k.point) ≫ inv (bracket (hij.trans hjl) hlm u γ) =
      (assocIso f g k).hom ≫ horCell (𝟙 f.point) (inv (bracket hjl hlm β γ) ≫ v) ≫
        inv (bracket hij (hjl.trans hlm) α v) := by
  have : IsIso (bracket (hij.trans hjl) hlm (bracket hij hjl α β) γ) := isIso_bracket _ _
  refine (cancel_epi (bracket (hij.trans hjl) hlm (bracket hij hjl α β) γ)).1 ?_
  rw [← Category.assoc, bracket_horCell, IsIso.hom_inv_id_assoc, Category.comp_id,
    IsIso.hom_inv_id, ← Category.assoc (bracket _ _ (bracket _ _ _ _) _),
    bracket_bracket_associator,
    ← Category.assoc, bracket_horCell, IsIso.hom_inv_id_assoc, Category.comp_id, IsIso.hom_inv_id]

/-- Inverse brackets with degenerate first side are compatible with the left unitor. -/
theorem inv_bracket_unit_left {f : MarkedArr h a b} {e : MarkedArr h a a} {hil : i ≤ l}
    (hi : markAt σ ω i = a.mark) (u : h.isPinned.Cell (edgeOf W ω i i) e.edge)
    (α : h.isPinned.Cell (edgeOf W ω i l) f.edge) [IsIso α]
    {iu : IsIso (bracket le_rfl hil u α)} :
    horCell (inv (unitCell ω i hi) ≫ u) (𝟙 f.point) ≫ inv (bracket le_rfl hil u α) ≫ α =
      (leftUnitorIso f).hom := by
  have : IsIso (bracket le_rfl hil (unitCell ω i hi) α) := isIso_bracket _ _
  refine (cancel_epi (bracket le_rfl hil (unitCell ω i hi) α)).1 ?_
  rw [← Category.assoc, bracket_horCell, IsIso.hom_inv_id_assoc, Category.comp_id,
    IsIso.hom_inv_id_assoc, bracket_leftUnitor]

/-- Inverse brackets with degenerate second side are compatible with the right unitor. -/
theorem inv_bracket_unit_right {f : MarkedArr h a b} {e : MarkedArr h b b} {hil : i ≤ l}
    (hl : markAt σ ω l = b.mark) (u : h.isPinned.Cell (edgeOf W ω l l) e.edge)
    (α : h.isPinned.Cell (edgeOf W ω i l) f.edge) [IsIso α]
    {iu : IsIso (bracket hil le_rfl α u)} :
    horCell (𝟙 f.point) (inv (unitCell ω l hl) ≫ u) ≫ inv (bracket hil le_rfl α u) ≫ α =
      (rightUnitorIso f).hom := by
  have : IsIso (bracket hil le_rfl α (unitCell ω l hl)) := isIso_bracket _ _
  refine (cancel_epi (bracket hil le_rfl α (unitCell ω l hl))).1 ?_
  rw [← Category.assoc, bracket_horCell, IsIso.hom_inv_id_assoc, Category.comp_id,
    IsIso.hom_inv_id_assoc, bracket_rightUnitor]

end Coherence

/-- The chain of a pointed simplex is coherent. -/
theorem PointedSimplex.isCoherent_chain (P : PointedSimplex h n) : P.chain.IsCoherent where
  assoc i j l m hij hjl hlm := by
    have := inv_bracket_assoc (f := P.arr i j hij) (g := P.arr j l hjl) (k := P.arr l m hlm)
      (x := P.arr i l (hij.trans hjl)) (y := P.arr j m (hjl.trans hlm)) (hij := hij) (hjl := hjl)
      (hlm := hlm) (ω := P.simplex) (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _) (x_1 := isIso_bracket _ _)
      (x_2 := isIso_bracket _ _) (x_3 := isIso_bracket _ _) (x_4 := isIso_bracket _ _)
    simp only [Category.comp_id] at this
    exact this
  unit_left i l hil := by
    have := inv_bracket_unit_left (a := ⟨markAt σ P.simplex i⟩) (f := P.arr i l hil)
      (e := P.arr i i le_rfl) (hil := hil) (ω := P.simplex) rfl (𝟙 _) (𝟙 _)
      (iu := isIso_bracket _ _)
    simp only [Category.comp_id] at this
    exact this
  unit_right i l hil := by
    have := inv_bracket_unit_right (b := ⟨markAt σ P.simplex l⟩) (f := P.arr i l hil)
      (e := P.arr l l le_rfl) (hil := hil) (ω := P.simplex) rfl (𝟙 _) (𝟙 _)
      (iu := isIso_bracket _ _)
    simp only [Category.comp_id] at this
    exact this

namespace ChainData

variable {P : ChainData h n}

/-- Composites followed by comparisons of composites are associative. -/
theorem IsCoherent.compPointing_assoc (hP : P.IsCoherent) {i j l m : Fin (n + 1)} {hij : i ≤ j}
    {hjl : j ≤ l} {hlm : l ≤ m} (π : Pointing (P.point i) (P.point j) (P.arr i j hij))
    (π' : Pointing (P.point j) (P.point l) (P.arr j l hjl))
    (π'' : Pointing (P.point l) (P.point m) (P.arr l m hlm)) :
    moveTo (compPointing (moveTo (compPointing π π') (P.comp i j l hij hjl).hom) π'')
        (P.comp i l m (le_trans hij hjl) hlm).hom =
      moveTo (compPointing π (moveTo (compPointing π' π'') (P.comp j l m hjl hlm).hom))
        (P.comp i j m hij (le_trans hjl hlm)).hom := by
  rw [compPointing_moveTo_left, compPointing_moveTo_right, ← FFT.compPointing_assoc,
    moveTo_moveTo, moveTo_moveTo, moveTo_moveTo, hP.assoc]

/-- The pointing of an identity is a unit on the left. -/
theorem IsCoherent.compPointing_unit_left (hP : P.IsCoherent) {i l : Fin (n + 1)} {hil : i ≤ l}
    (π : Pointing (P.point i) (P.point l) (P.arr i l hil)) :
    moveTo (compPointing (moveTo (idPointing (P.point i)) (P.unit i).hom) π)
      (P.comp i i l le_rfl hil).hom = π := by
  rw [compPointing_moveTo_left, moveTo_moveTo, hP.unit_left, compPointing_id_left]

/-- The pointing of an identity is a unit on the right. -/
theorem IsCoherent.compPointing_unit_right (hP : P.IsCoherent) {i l : Fin (n + 1)} {hil : i ≤ l}
    (π : Pointing (P.point i) (P.point l) (P.arr i l hil)) :
    moveTo (compPointing π (moveTo (idPointing (P.point l)) (P.unit l).hom))
      (P.comp i l l hil le_rfl).hom = π := by
  rw [compPointing_moveTo_right, moveTo_moveTo, hP.unit_right, compPointing_id_right]

/-- The pointing of a marking of a restriction at given indices. -/
noncomputable def pointingAt {m : ℕ} {θ : Fin (m + 1) →o Fin (n + 1)}
    (x : (P.image (markMapId h) θ).Marking) {i j : Fin (n + 1)} {i' j' : Fin (m + 1)}
    (hi : θ i' = i) (hj : θ j' = j) (h' : i' ≤ j') (hij : i ≤ j) :
    Pointing (P.point i) (P.point j) (P.arr i j hij) := by
  subst hi hj
  exact x.pointing i' j' h'

/-- Restricted markings respect composites at given indices. -/
theorem pointingAt_comp {m : ℕ} {θ : Fin (m + 1) →o Fin (n + 1)}
    (x : (P.image (markMapId h) θ).Marking) {i j l : Fin (n + 1)} {i' j' l' : Fin (m + 1)}
    (hi : θ i' = i) (hj : θ j' = j) (hl : θ l' = l) (h' : i' ≤ j') (h'' : j' ≤ l')
    (hij : i ≤ j) (hjl : j ≤ l) :
    pointingAt x hi hl (h'.trans h'') (hij.trans hjl) =
      moveTo (compPointing (pointingAt x hi hj h' hij) (pointingAt x hj hl h'' hjl))
        (P.comp i j l hij hjl).hom := by
  subst hi hj hl
  refine (x.pointing_comp i' j' l' h' h'').trans (congrArg (moveTo _) ?_)
  change inv ((markMapId h).compCell _ _) ≫ (markMapId h).cell _ = _
  simp only [compCell_markMapId, cell_markMapId]
  erw [IsIso.inv_id, Category.id_comp]

/-- Restricted markings respect identities at given indices. -/
theorem pointingAt_unit {m : ℕ} {θ : Fin (m + 1) →o Fin (n + 1)}
    (x : (P.image (markMapId h) θ).Marking) {i : Fin (n + 1)} {i' : Fin (m + 1)}
    (hi : θ i' = i) :
    pointingAt x hi hi le_rfl le_rfl = moveTo (idPointing (P.point i)) (P.unit i).hom := by
  subst hi
  refine (x.pointing_unit i').trans (congrArg (moveTo _) ?_)
  change inv ((markMapId h).idCell _) ≫ (markMapId h).cell _ = _
  simp only [idCell_markMapId, cell_markMapId]
  erw [IsIso.inv_id, Category.id_comp]

/-- Restricting a marking does not change its pointings. -/
theorem pointingAt_image {m : ℕ} {θ : Fin (m + 1) →o Fin (n + 1)} (y : P.Marking)
    {i j : Fin (n + 1)} {i' j' : Fin (m + 1)} (hi : θ i' = i) (hj : θ j' = j) (h' : i' ≤ j')
    (hij : i ≤ j) :
    pointingAt (y.image (markMapId h) θ) hi hj h' hij = y.pointing i j hij := by
  subst hi hj
  exact mapPointing_markMapId _

/-- A marking of a restriction is given by its pointings at the indices of the chain. -/
theorem pointingAt_self {m : ℕ} {θ : Fin (m + 1) →o Fin (n + 1)}
    (x : (P.image (markMapId h) θ).Marking) {i' j' : Fin (m + 1)} (h' : i' ≤ j') :
    pointingAt x rfl rfl h' (θ.monotone h') = x.pointing i' j' h' :=
  rfl

variable (p q : ℕ)

/-- The indices up to `p`. -/
def frontIndex : Fin (p + 1) →o Fin (p + q + 1) where
  toFun i := ⟨i, by omega⟩
  monotone' _ _ hij := hij

/-- The indices from `p`. -/
def backIndex : Fin (q + 1) →o Fin (p + q + 1) where
  toFun i := ⟨p + i, by omega⟩
  monotone' _ _ hij := Fin.mk_le_mk.2 (Nat.add_le_add_left hij p)

variable {p q}

/-- **A marking is a pair of markings of the parts up to and from an index.** -/
theorem bijective_front_back {P : ChainData h (p + q)} (hP : P.IsCoherent) :
    Function.Bijective fun y : P.Marking ↦
      (y.image (markMapId h) (frontIndex p q), y.image (markMapId h) (backIndex p q)) := by
  have hi : ∀ (i : Fin (p + q + 1)) (e : i.1 ≤ p),
      frontIndex p q ⟨i.1, Nat.lt_succ_of_le e⟩ = i := fun _ _ ↦ rfl
  have he : ∀ (i : Fin (p + q + 1)), p ≤ i.1 → backIndex p q ⟨i.1 - p, by omega⟩ = i :=
    fun i e ↦ Fin.ext (Nat.add_sub_cancel' e)
  let c : Fin (p + q + 1) := ⟨p, by omega⟩
  refine ⟨fun y y' e ↦ ?_, fun ⟨x, z⟩ ↦ ?_⟩
  · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    dsimp only at e₁ e₂
    have hf : ∀ i j hij, j.1 ≤ p → y.pointing i j hij = y'.pointing i j hij := fun i j hij hj ↦ by
      have hi' : i.1 ≤ p := le_trans hij hj
      rw [← pointingAt_image y (hi i hi') (hi j hj) hij hij, e₁, pointingAt_image]
    have hb : ∀ i j hij, p ≤ i.1 → y.pointing i j hij = y'.pointing i j hij := fun i j hij hi' ↦ by
      have hj : p ≤ j.1 := le_trans hi' hij
      rw [← pointingAt_image y (he i hi') (he j hj)
        (Fin.mk_le_mk.2 (Nat.sub_le_sub_right hij p)) hij, e₂, pointingAt_image]
    refine Marking.ext (funext fun i ↦ funext fun j ↦ funext fun hij ↦ ?_)
    by_cases hj : j.1 ≤ p
    · exact hf i j hij hj
    by_cases hi' : p ≤ i.1
    · exact hb i j hij hi'
    have hic : i ≤ c := Fin.le_def.2 (by simp only [c]; omega)
    have hcj : c ≤ j := Fin.le_def.2 (by simp only [c]; omega)
    rw [y.pointing_comp i c j hic hcj, y'.pointing_comp i c j hic hcj,
      hf i c hic le_rfl, hb c j hcj le_rfl]
  · let F := fun i j (hij : i ≤ j) (hj : j.1 ≤ p) ↦
      pointingAt x (hi i (le_trans hij hj)) (hi j hj) hij hij
    let B := fun i j (hij : i ≤ j) (hi' : p ≤ i.1) ↦
      pointingAt z (he i hi') (he j (le_trans hi' hij))
        (Fin.mk_le_mk.2 (Nat.sub_le_sub_right hij p)) hij
    let π : ∀ i j (hij : i ≤ j), Pointing (P.point i) (P.point j) (P.arr i j hij) :=
      fun i j hij ↦ if h₁ : p ≤ i.1 then B i j hij h₁ else if h₂ : j.1 ≤ p then F i j hij h₂
        else moveTo (compPointing (F i c (Fin.le_def.2 (by simp only [c]; omega)) le_rfl)
          (B c j (Fin.le_def.2 (by simp only [c]; omega)) le_rfl))
            (P.comp i c j _ _).hom
    have hπB : ∀ i j hij (e : p ≤ i.1), π i j hij = B i j hij e := fun i j hij e ↦ dif_pos e
    have hπF : ∀ i j hij (e : j.1 ≤ p), π i j hij = F i j hij e := fun i j hij e ↦ by
      by_cases h₁ : p ≤ i.1
      · obtain rfl : i = c := Fin.ext (le_antisymm (le_trans hij e) h₁)
        obtain rfl : j = c := Fin.ext (le_antisymm e hij)
        rw [hπB c c hij h₁]
        exact (pointingAt_unit z _).trans (pointingAt_unit x _).symm
      · exact (dif_neg h₁).trans (dif_pos e)
    have hFcomp : ∀ i j l hij hjl (e : l.1 ≤ p), F i l (le_trans hij hjl) e =
        moveTo (compPointing (F i j hij (le_trans hjl e)) (F j l hjl e))
          (P.comp i j l hij hjl).hom :=
      fun i j l hij hjl e ↦ pointingAt_comp x _ _ _ _ _ _ _
    have hBcomp : ∀ i j l hij hjl (e : p ≤ i.1), B i l (le_trans hij hjl) e =
        moveTo (compPointing (B i j hij e) (B j l hjl (le_trans e hij)))
          (P.comp i j l hij hjl).hom :=
      fun i j l hij hjl e ↦ pointingAt_comp z _ _ _ _ _ _ _
    have hπ : ∀ i l (hil : i ≤ l) (hic : i ≤ c) (hcl : c ≤ l), π i l hil =
        moveTo (compPointing (F i c hic le_rfl) (B c l hcl le_rfl))
          (P.comp i c l hic hcl).hom := by
      intro i l hil hic hcl
      by_cases h₁ : p ≤ i.1
      · obtain rfl : i = c := Fin.ext (le_antisymm hic h₁)
        rw [hπB c l hil h₁]
        exact ((hP.compPointing_unit_left (B c l hcl le_rfl)).symm).trans (congrArg (fun t ↦
          moveTo (compPointing t _) _) (pointingAt_unit x _).symm)
      by_cases h₂ : l.1 ≤ p
      · obtain rfl : l = c := Fin.ext (le_antisymm h₂ hcl)
        rw [hπF i c hil h₂]
        exact ((hP.compPointing_unit_right (F i c hic le_rfl)).symm).trans (congrArg (fun t ↦
          moveTo (compPointing _ t) _) (pointingAt_unit z _).symm)
      exact (dif_neg h₁).trans (dif_neg h₂)
    refine ⟨{ pointing := π, pointing_unit := fun i ↦ ?_, pointing_comp := fun i j l hij hjl ↦ ?_ },
      Prod.ext ?_ ?_⟩
    · by_cases h₁ : p ≤ i.1
      · rw [hπB i i _ h₁]
        exact pointingAt_unit z _
      · rw [hπF i i _ (Nat.le_of_not_le h₁)]
        exact pointingAt_unit x _
    · by_cases h₁ : p ≤ i.1
      · rw [hπB i l _ h₁, hπB i j hij h₁, hπB j l hjl (le_trans h₁ hij)]
        exact hBcomp i j l hij hjl h₁
      by_cases h₂ : l.1 ≤ p
      · rw [hπF i l _ h₂, hπF i j hij (le_trans hjl h₂), hπF j l hjl h₂]
        exact hFcomp i j l hij hjl h₂
      have hic : i ≤ c := Fin.le_def.2 (by simp only [c]; omega)
      have hcl : c ≤ l := Fin.le_def.2 (by simp only [c]; omega)
      by_cases h₃ : j.1 ≤ p
      · have hjc : j ≤ c := h₃
        rw [hπ i l _ hic hcl, hπF i j hij h₃, hπ j l hjl hjc hcl,
          hFcomp i j c hij hjc le_rfl]
        exact hP.compPointing_assoc _ _ _
      · have hcj : c ≤ j := Nat.le_of_not_le h₃
        rw [hπ i l _ hic hcl, hπ i j hij hic hcj, hπB j l hjl hcj,
          hBcomp c j l hcj hjl le_rfl]
        exact (hP.compPointing_assoc _ _ _).symm
    · refine Marking.ext (funext fun i' ↦ funext fun j' ↦ funext fun h' ↦ ?_)
      refine (mapPointing_markMapId _).trans ?_
      exact (hπF _ _ _ (Nat.lt_succ_iff.1 j'.2)).trans (pointingAt_self x h')
    · refine Marking.ext (funext fun i' ↦ funext fun j' ↦ funext fun h' ↦ ?_)
      refine (mapPointing_markMapId _).trans ?_
      refine (hπB _ _ _ (Nat.le_add_right p i'.1)).trans ?_
      have key : ∀ (a b : Fin (q + 1)) (ea : a = i') (eb : b = j') (hab : a ≤ b)
          (e₁ : backIndex p q a = backIndex p q i') (e₂ : backIndex p q b = backIndex p q j'),
          pointingAt z e₁ e₂ hab ((backIndex p q).monotone h') = z.pointing i' j' h' := by
        rintro a b rfl rfl hab e₁ e₂
        rfl
      exact key _ _ (Fin.ext (Nat.add_sub_cancel_left p i'.1))
        (Fin.ext (Nat.add_sub_cancel_left p j'.1)) _ _ _

end ChainData

end BraidedDualizability.FFT
