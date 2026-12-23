/-
The stages of a surface banded along two families of circles.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.BandStagesReindex
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.BandGrid
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.BandedStages

/-!
# The stages of two families of circles

A surface banded along two families of circles without a common vertex on their rims has stages
for the sets of circles of both: the surface with some bands of the one and some of the other,
closed by discs, with the plans and sides of the two families.

## Main definitions

* `TuraevViro.Surfaces.gridComplex`, `gridOrientation`, `gridMarked`: the surfaces of the stages.
* `TuraevViro.Surfaces.gridDiscLeft`, `gridDiscRight`: their discs as those of nested stages.
* `TuraevViro.Surfaces.IsBanded.gridStages`: **the stages.**

## Main results

* `TuraevViro.Surfaces.IsBanded.nonempty_gridClosure`: the surfaces are closed by discs.
-/

open PreAbstractSimplicialComplex Function TuraevViro.Excision
open ShortProofs.TuraevViroExtended.Pieces

noncomputable section

namespace TuraevViro.Surfaces

variable {n N N' : ℕ} {J J' ι : Type}

/-- The surface with some bands of each of two families. -/
abbrev gridComplex (K K₁ K₂ : PreAbstractSimplicialComplex (Fin n)) (gA gR : Fin N → Fin n)
    (col : Fin N → J) (gA' gR' : Fin N' → Fin n) (col' : Fin N' → J') (S₁ : Set J) (S₂ : Set J') :
    PreAbstractSimplicialComplex (Fin n) :=
  bandComplex (bandComplex K K₂ gA' gR' col' S₂) (bandComplex K₁ K₂ gA' gR' col' S₂) gA gR col S₁

/-- Its orientation. -/
abbrev gridOrientation (K : PreAbstractSimplicialComplex (Fin n)) (P : Set (Fin 3 → Fin n))
    (K₁ K₂ : PreAbstractSimplicialComplex (Fin n)) (gA gR : Fin N → Fin n) (col : Fin N → J)
    (gA' gR' : Fin N' → Fin n) (col' : Fin N' → J') (S₁ : Set J) (S₂ : Set J') :
    Set (Fin 3 → Fin n) :=
  bandOrientation (bandComplex K K₂ gA' gR' col' S₂) (bandOrientation K P K₂ gA' gR' col' S₂)
    (bandComplex K₁ K₂ gA' gR' col' S₂) gA gR col S₁

/-- The outer marked vertices, and two for every open circle of either family. -/
def gridMarked (v : ι → Fin n) (gA gR : Fin N → Fin n) (mk : J → Fin N)
    (gA' gR' : Fin N' → Fin n) (mk' : J' → Fin N') (S : Set (J ⊕ J')) :
    ι ⊕ {x : J ⊕ J' // x ∉ S} × Bool → Fin n :=
  Sum.elim v fun x => cond x.2 (Sum.elim (gA ∘ mk) (gA' ∘ mk') x.1.1)
    (Sum.elim (gR ∘ mk) (gR' ∘ mk') x.1.1)

/-- The discs of the first family beside some bands of the second, among those of both. -/
def gridDiscLeft {S : Set (J ⊕ J')} {S₁ : Set J} {S₂ : Set J'}
    (h₁ : ∀ j, j ∉ S₁ → Sum.inl j ∉ S) (h₂ : ∀ j, j ∉ S₂ → Sum.inr j ∉ S) :
    (ι ⊕ {j : J' // j ∉ S₂} × Bool) ⊕ {j : J // j ∉ S₁} × Bool →
      ι ⊕ {x : J ⊕ J' // x ∉ S} × Bool :=
  Sum.elim (Sum.map id (Prod.map (Subtype.map Sum.inr h₂) id))
    fun x => Sum.inr (Subtype.map Sum.inl h₁ x.1, x.2)

/-- The discs of the second family beside some bands of the first, among those of both. -/
def gridDiscRight {S : Set (J ⊕ J')} {S₁ : Set J} {S₂ : Set J'}
    (h₁ : ∀ j, j ∉ S₁ → Sum.inl j ∉ S) (h₂ : ∀ j, j ∉ S₂ → Sum.inr j ∉ S) :
    (ι ⊕ {j : J // j ∉ S₁} × Bool) ⊕ {j : J' // j ∉ S₂} × Bool →
      ι ⊕ {x : J ⊕ J' // x ∉ S} × Bool :=
  Sum.elim (Sum.map id (Prod.map (Subtype.map Sum.inl h₁) id))
    fun x => Sum.inr (Subtype.map Sum.inr h₂ x.1, x.2)

variable {S : Set (J ⊕ J')} {S₁ : Set J} {S₂ : Set J'}
  (hS₁ : ∀ j, Sum.inl j ∈ S ↔ j ∈ S₁) (hS₂ : ∀ j, Sum.inr j ∈ S ↔ j ∈ S₂)

/-- These are all discs. -/
theorem bijective_gridDiscLeft :
    Bijective (gridDiscLeft (ι := ι) (fun j => mt (hS₁ j).1) fun j => mt (hS₂ j).1) := by
  refine ⟨?_, ?_⟩
  · rintro ((a | ⟨⟨j, hj⟩, b⟩) | ⟨⟨j, hj⟩, b⟩) ((a' | ⟨⟨j', hj'⟩, b'⟩) | ⟨⟨j', hj'⟩, b'⟩) e <;>
      cases e <;> rfl
  · rintro (a | ⟨⟨j | j, hj⟩, b⟩)
    exacts [⟨Sum.inl (Sum.inl a), rfl⟩, ⟨Sum.inr (⟨j, mt (hS₁ j).2 hj⟩, b), rfl⟩,
      ⟨Sum.inl (Sum.inr (⟨j, mt (hS₂ j).2 hj⟩, b)), rfl⟩]

/-- These are all discs. -/
theorem bijective_gridDiscRight :
    Bijective (gridDiscRight (ι := ι) (fun j => mt (hS₁ j).1) fun j => mt (hS₂ j).1) := by
  refine ⟨?_, ?_⟩
  · rintro ((a | ⟨⟨j, hj⟩, b⟩) | ⟨⟨j, hj⟩, b⟩) ((a' | ⟨⟨j', hj'⟩, b'⟩) | ⟨⟨j', hj'⟩, b'⟩) e <;>
      cases e <;> rfl
  · rintro (a | ⟨⟨j | j, hj⟩, b⟩)
    exacts [⟨Sum.inl (Sum.inl a), rfl⟩, ⟨Sum.inl (Sum.inr (⟨j, mt (hS₁ j).2 hj⟩, b)), rfl⟩,
      ⟨Sum.inr (⟨j, mt (hS₂ j).2 hj⟩, b), rfl⟩]

/-- The discs of the first family beside some of the second, renamed. -/
def gridEquivLeft : (ι ⊕ {j : J' // j ∉ S₂} × Bool) ⊕ {j : J // j ∉ S₁} × Bool ≃
    ι ⊕ {x : J ⊕ J' // x ∉ S} × Bool :=
  Equiv.ofBijective _ (bijective_gridDiscLeft hS₁ hS₂)

/-- The discs of the second family beside some of the first, renamed. -/
def gridEquivRight : (ι ⊕ {j : J // j ∉ S₁} × Bool) ⊕ {j : J' // j ∉ S₂} × Bool ≃
    ι ⊕ {x : J ⊕ J' // x ∉ S} × Bool :=
  Equiv.ofBijective _ (bijective_gridDiscRight hS₁ hS₂)

variable {v : ι → Fin n} {gA gR : Fin N → Fin n} {mk : J → Fin N} {gA' gR' : Fin N' → Fin n}
  {mk' : J' → Fin N'}

/-- The marked vertices of the first family beside some of the second. -/
theorem gridMarked_left (x : (ι ⊕ {j : J' // j ∉ S₂} × Bool) ⊕ {j : J // j ∉ S₁} × Bool) :
    gridMarked v gA gR mk gA' gR' mk' S (gridEquivLeft hS₁ hS₂ x) =
      bandMarked (bandMarked v gA' gR' mk' S₂) gA gR mk S₁ x := by
  rcases x with (a | ⟨j, b⟩) | ⟨j, b⟩ <;> rfl

/-- The marked vertices of the second family beside some of the first. -/
theorem gridMarked_right (x : (ι ⊕ {j : J // j ∉ S₁} × Bool) ⊕ {j : J' // j ∉ S₂} × Bool) :
    gridMarked v gA gR mk gA' gR' mk' S (gridEquivRight hS₁ hS₂ x) =
      bandMarked (bandMarked v gA gR mk S₁) gA' gR' mk' S₂ x := by
  rcases x with (a | ⟨j, b⟩) | ⟨j, b⟩ <;> rfl

namespace IsBanded

variable {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {K₁ K₂ : PreAbstractSimplicialComplex (Fin n)} {P₁ P₂ : Set (Fin 3 → Fin n)}
  {col : Fin N → J} {col' : Fin N' → J'} {nxt : Equiv.Perm (Fin N)} {nxt' : Equiv.Perm (Fin N')}
  (h₁ : IsBanded K P K₁ P₁ gA gR col nxt) (h₂ : IsBanded K P K₂ P₂ gA' gR' col' nxt')
  (hdisj : ∀ u w, gA u ≠ gA' w ∧ gA u ≠ gR' w ∧ gR u ≠ gA' w ∧ gR u ≠ gR' w)
  (hmk : ∀ j, col (mk j) = j) (hmk' : ∀ j, col' (mk' j) = j) (T : DiscClosure K P v)

include h₁ h₂ hdisj hmk hmk' T hS₁ hS₂ in
/-- **The surface of a stage is closed by discs.** -/
theorem nonempty_gridClosure :
    Nonempty (DiscClosure (gridComplex K K₁ K₂ gA gR col gA' gR' col' S₁ S₂)
      (gridOrientation K P K₁ K₂ gA gR col gA' gR' col' S₁ S₂)
      (gridMarked v gA gR mk gA' gR' mk' S)) :=
  ((bandComplex_isBanded h₁ h₂ hdisj S₂).nonempty_discClosure
      (h₂.nonempty_discClosure T mk' hmk' S₂).some mk hmk S₁).elim fun U =>
    nonempty_discClosure_rename U rfl rfl (gridEquivLeft hS₁ hS₂) (gridMarked_left hS₁ hS₂)

variable [DecidableEq J] [DecidableEq J'] (sh : J → LadderShape) (sh' : J' → LadderShape)
  (o : ∀ j, Fin ((sh j).period + (sh j).period) → Fin (N + N))
  (o' : ∀ j, Fin ((sh' j).period + (sh' j).period) → Fin (N' + N'))
  (hsh : ∀ j, IsShapeOf (sh j) (minimalPeriod (⇑nxt) (mk j)) (bandX nxt (mk j))
    (bandY nxt (mk j)) (bandTurn nxt (mk j)) (o j))
  (hsh' : ∀ j, IsShapeOf (sh' j) (minimalPeriod (⇑nxt') (mk' j)) (bandX nxt' (mk' j))
    (bandY nxt' (mk' j)) (bandTurn nxt' (mk' j)) (o' j))

/-- **The stages of two families of circles.** -/
def gridStages :
    BandStages n (ι ⊕ {x : J ⊕ J' // x ∉ (∅ : Set (J ⊕ J'))} × Bool)
      fun x => (Sum.elim sh sh' x).plan where
  Disc S := ι ⊕ {x : J ⊕ J' // x ∉ (S : Set (J ⊕ J'))} × Bool
  complex S := gridComplex K K₁ K₂ gA gR col gA' gR' col' (Sum.inl ⁻¹' (S : Set (J ⊕ J')))
    (Sum.inr ⁻¹' (S : Set (J ⊕ J')))
  orient S := gridOrientation K P K₁ K₂ gA gR col gA' gR' col'
    (Sum.inl ⁻¹' (S : Set (J ⊕ J'))) (Sum.inr ⁻¹' (S : Set (J ⊕ J')))
  marked S := gridMarked v gA gR mk gA' gR' mk' S
  closure S := (nonempty_gridClosure (fun _ => Iff.rfl) (fun _ => Iff.rfl) h₁ h₂ hdisj hmk hmk'
    T).some
  disc S := circleDisc (S : Set (J ⊕ J'))
  injective_disc S := injective_circleDisc (S : Set (J ⊕ J'))
  left x := Sum.inr (⟨x, Set.notMem_empty x⟩, true)
  right x := Sum.inr (⟨x, Set.notMem_empty x⟩, false)
  side x := match x with
    | Sum.inl j => fun d => ((Fin.addCases gR gA : Fin (N + N) → Fin n) (o j d.1.1),
        (Fin.addCases gR gA : Fin (N + N) → Fin n) (o j d.1.2))
    | Sum.inr j => fun d => ((Fin.addCases gR' gA' : Fin (N' + N') → Fin n) (o' j d.1.1),
        (Fin.addCases gR' gA' : Fin (N' + N') → Fin n) (o' j d.1.2))
  cut := Sum.elim (fun j => (gA (mk j), gR (mk j))) fun j => (gA' (mk' j), gR' (mk' j))
  mem_faces x := (Sum.elim sh sh' x).plan_spec.2.2.1
  exists_mem_word x := (Sum.elim sh sh' x).exists_mem_word
  word_ne x := (Sum.elim sh sh' x).word_ne
  spokes_ne x := (Sum.elim sh sh' x).plan_spec.2.2.2.1
  nonempty_band {S T'} x hx hT := by
    have hdisj' : ∀ w u, gA' w ≠ gA u ∧ gA' w ≠ gR u ∧ gR' w ≠ gA u ∧ gR' w ≠ gR u :=
      fun w u => ⟨(hdisj u w).1.symm, (hdisj u w).2.2.1.symm, (hdisj u w).2.1.symm,
        (hdisj u w).2.2.2.symm⟩
    rcases x with j | j
    · have hT₁ : Sum.inl ⁻¹' (T' : Set (J ⊕ J')) =
          insert j (Sum.inl ⁻¹' (S : Set (J ⊕ J'))) := by
        ext i
        simp [hT]
      have hT₂ : Sum.inr ⁻¹' (T' : Set (J ⊕ J')) = Sum.inr ⁻¹' (S : Set (J ⊕ J')) := by
        ext i
        simp [hT]
      have hb := bandComplex_isBanded h₁ h₂ hdisj (Sum.inr ⁻¹' (S : Set (J ⊕ J')))
      let U₂ := (h₂.nonempty_discClosure T mk' hmk' (Sum.inr ⁻¹' (S : Set (J ⊕ J')))).some
      obtain ⟨A⟩ := hb.nonempty_stageBand hmk (S := Sum.inl ⁻¹' (S : Set (J ⊕ J')))
        (j := j) (fun hj => hx (Finset.mem_coe.1 hj)) rfl (hsh j)
        (hb.nonempty_discClosure U₂ mk hmk _).some (hb.nonempty_discClosure U₂ mk hmk _).some
      exact A.nonempty_rename _ _
        (gridEquivLeft (fun _ => Iff.rfl) fun _ => Iff.rfl)
        (gridEquivLeft (fun i => Set.ext_iff.1 hT₁ i) fun i => Set.ext_iff.1 hT₂ i)
        rfl rfl (congrArg₂ (gridComplex K K₁ K₂ gA gR col gA' gR' col') hT₁ hT₂)
        (congrArg₂ (gridOrientation K P K₁ K₂ gA gR col gA' gR' col') hT₁ hT₂)
        (gridMarked_left _ _) (gridMarked_left _ _)
        (gridDiscLeft (fun i _ => Set.notMem_empty (Sum.inl i))
          fun i _ => Set.notMem_empty (Sum.inr i))
        (funext fun z => by rcases z with (z | z) | z <;> rfl)
        (funext fun z => by rcases z with (z | z) | z <;> rfl) rfl rfl
    · have hT₁ : Sum.inl ⁻¹' (T' : Set (J ⊕ J')) = Sum.inl ⁻¹' (S : Set (J ⊕ J')) := by
        ext i
        simp [hT]
      have hT₂ : Sum.inr ⁻¹' (T' : Set (J ⊕ J')) =
          insert j (Sum.inr ⁻¹' (S : Set (J ⊕ J'))) := by
        ext i
        simp [hT]
      have hb := bandComplex_isBanded h₂ h₁ hdisj' (Sum.inl ⁻¹' (S : Set (J ⊕ J')))
      let U₁ := (h₁.nonempty_discClosure T mk hmk (Sum.inl ⁻¹' (S : Set (J ⊕ J')))).some
      obtain ⟨A⟩ := hb.nonempty_stageBand hmk' (S := Sum.inr ⁻¹' (S : Set (J ⊕ J')))
        (j := j) (fun hj => hx (Finset.mem_coe.1 hj)) rfl (hsh' j)
        (hb.nonempty_discClosure U₁ mk' hmk' _).some (hb.nonempty_discClosure U₁ mk' hmk' _).some
      exact A.nonempty_rename _ _
        (gridEquivRight (fun _ => Iff.rfl) fun _ => Iff.rfl)
        (gridEquivRight (fun i => Set.ext_iff.1 hT₁ i) fun i => Set.ext_iff.1 hT₂ i)
        (bandComplex_grid (P := P) _ _).1 (bandComplex_grid (P := P) _ _).2
        ((congrArg₂ (gridComplex K K₁ K₂ gA gR col gA' gR' col') hT₁ hT₂).trans
          (bandComplex_grid (P := P) _ _).1)
        ((congrArg₂ (gridOrientation K P K₁ K₂ gA gR col gA' gR' col') hT₁ hT₂).trans
          (bandComplex_grid (P := P) _ _).2)
        (gridMarked_right _ _) (gridMarked_right _ _)
        (gridDiscRight (fun i _ => Set.notMem_empty (Sum.inl i))
          fun i _ => Set.notMem_empty (Sum.inr i))
        (funext fun z => by rcases z with (z | z) | z <;> rfl)
        (funext fun z => by rcases z with (z | z) | z <;> rfl) rfl rfl

end IsBanded

end TuraevViro.Surfaces

end
