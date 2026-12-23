import Canon.TangleGeneral.DimensionZero.Proofs.Stages
import Canon.TangleGeneral.Local.Proofs.Cells
import Canon.TangleGeneral.Local.Proofs.Degrees
import Canon.TangleGeneral.Local.Proofs.Grid
import Canon.TangleGeneral.Slices.Proofs.LabelledZero.Small
import Canon.TangleGeneral.Slices.Proofs.LabelledZero.StageOne

/-!
# Coloured configurations with at most one curve suffice

In one simplicial degree the small coloured configurations with at most `r + 1` curves arise from
those with at most `r` by attaching, for each set of `r + 1` curves with a small finest
configuration and each colouring of it, the representable of its cuts along the maps that miss an
end.  For `r ≥ 1` some direction has two cuts, so this is local; hence the configurations with at
most one curve include locally in all coloured configurations.

## Main definitions

* `TangleGeneral.DimensionZero.colouredFinest`: a finest configuration with colours.
* `TangleGeneral.DimensionZero.ColouredCell`: the cells of one step.

## Main results

* `TangleGeneral.DimensionZero.isLocal_colouredFewSub_ι`: one curve suffices.
-/

open CategoryTheory Simplicial Opposite InfinityCat
open Canon (TopologicalSimplex)

noncomputable section

namespace TangleGeneral.DimensionZero

variable {X : Type} [TopologicalSpace X] {d : ℕ}

/-- More curves are allowed by a larger bound. -/
theorem colouredFewSub_le_succ (r : ℕ) :
    colouredFewSub X d r ≤ colouredFewSub X d (r + 1) :=
  fun _ _ _ h => ⟨h.1, h.2.trans r.le_succ⟩

/-- Configurations with few curves are small. -/
theorem colouredFewSub_le_colouredSmallSub (r : ℕ) :
    colouredFewSub X d r ≤ colouredSmallSub X d :=
  fun _ _ _ h => h.1

section Finest

variable {q : ℕ} {T : Finset (Curve d q)}

/-- A relabelling of a finest configuration spans exactly when it has all the curves. -/
theorem isSpanning_iff_card_le {K : Fin d → SimplexCategory}
    (hT : ∀ a ∈ T, ∀ b ∈ T, ∀ t, a.toFun t = b.toFun t → a = b) (g : K ⟶ cutShape T) :
    IsSpanning g ↔ T.card ≤ ((finest T hT).reindex g).points.card := by
  rw [← curves_reindex_finest_eq_iff hT g, ← Labelled.card_curves]
  exact ⟨fun h => h.symm ▸ le_rfl,
    fun h => Finset.eq_of_subset_of_card_le (curves_reindex_finest_subset hT g) h⟩

open Classical in
/-- The finest configuration of a set of curves with given colours. -/
def colouredFinest (T : Finset (Curve d q))
    (hT : ∀ a ∈ T, ∀ b ∈ T, ∀ t, a.toFun t = b.toFun t → a = b)
    (c : T → C(TopologicalSimplex q, X)) : Coloured X (cutShape T) q where
  points := T.attach.image fun a => (c a, a.1, finestCell a)
  eq_of_toFun_eq := by
    rintro _ h₁ _ h₂ t h
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 h₂
    obtain rfl := Subtype.ext (hT a.1 a.2 b.1 b.2 t h)
    rfl
  lt_of_cell_lt := by
    rintro _ h₁ _ h₂ i h t
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 h₂
    exact (finest T hT).lt_of_cell_lt (a.1, finestCell a) (mem_finest.2 ⟨a.2, rfl⟩)
      (b.1, finestCell b) (mem_finest.2 ⟨b.2, rfl⟩) i h t

variable {hT : ∀ a ∈ T, ∀ b ∈ T, ∀ t, a.toFun t = b.toFun t → a = b}
  {c : T → C(TopologicalSimplex q, X)}

/-- Forgetting the colours gives the finest configuration. -/
theorem uncolour_colouredFinest : (colouredFinest T hT c).uncolour = finest T hT := by
  classical
  refine Labelled.ext (Finset.ext fun x => ?_)
  simp [Coloured.mem_uncolour, colouredFinest, finest, eq_comm]

/-- The colours of a relabelling of a coloured finest configuration. -/
theorem colour_eq_of_mem_reindex {K : Fin d → SimplexCategory} {g : K ⟶ cutShape T}
    {u : C(TopologicalSimplex q, X)} {a : Curve d q} {p : DeltaN.Cell K}
    (h : (u, a, p) ∈ ((colouredFinest T hT c).reindex g).points) (ha : a ∈ T) :
    u = c ⟨a, ha⟩ := by
  classical
  obtain ⟨p', hp', -⟩ := Coloured.mem_reindex.1 h
  simp only [colouredFinest, Finset.mem_image] at hp'
  obtain ⟨b, -, e⟩ := hp'
  obtain ⟨rfl, e'⟩ := Prod.ext_iff.1 e
  exact congrArg c (Subtype.ext (Prod.ext_iff.1 e').1)

end Finest

/-- A coloured relabelling with all of at least as many curves as its finest configuration
determines the curves, the colours and the map. -/
theorem eq_of_reindex_colouredFinest {q : ℕ} {K : Fin d → SimplexCategory}
    {T T' : Finset (Curve d q)}
    {hT : ∀ a ∈ T, ∀ b ∈ T, ∀ t, a.toFun t = b.toFun t → a = b}
    {hT' : ∀ a ∈ T', ∀ b ∈ T', ∀ t, a.toFun t = b.toFun t → a = b}
    {u : T → C(TopologicalSimplex q, X)} {u' : T' → C(TopologicalSimplex q, X)}
    {g : K ⟶ cutShape T} {g' : K ⟶ cutShape T'}
    (e₁ : (colouredFinest T hT u).reindex g = (colouredFinest T' hT' u').reindex g')
    (hle : T.card ≤ ((finest T hT).reindex g).curves.card)
    (hle' : T'.card ≤ ((finest T hT).reindex g).curves.card) :
    T = T' ∧ HEq u u' ∧ HEq g g' := by
  classical
  have e₂ : (finest T hT).reindex g = (finest T' hT').reindex g' := by
    rw [← uncolour_colouredFinest (c := u), ← uncolour_colouredFinest (c := u'),
      ← Coloured.uncolour_reindex, ← Coloured.uncolour_reindex, e₁]
  have hT₁ : ((finest T hT).reindex g).curves = T :=
    Finset.eq_of_subset_of_card_le (curves_reindex_finest_subset hT g) hle
  have hT₂ : ((finest T hT).reindex g).curves = T' := by
    rw [e₂] at hle' ⊢
    exact Finset.eq_of_subset_of_card_le (curves_reindex_finest_subset hT' g') hle'
  obtain rfl : T = T' := hT₁.symm.trans hT₂
  obtain ⟨g₀, -, huniq⟩ := existsUnique_reindex_finest hT _ hT₁
  obtain rfl : g = g' := (huniq g rfl).trans (huniq g' e₂.symm).symm
  obtain rfl : u = u' := funext fun b => by
    obtain ⟨p, hp⟩ := Labelled.mem_curves.1 (hT₁.symm ▸ b.2 :
      b.1 ∈ ((finest T hT).reindex g).curves)
    rw [← uncolour_colouredFinest (c := u), ← Coloured.uncolour_reindex] at hp
    obtain ⟨v, hv⟩ := Coloured.mem_uncolour.1 hp
    exact (colour_eq_of_mem_reindex hv b.2).symm.trans
      (colour_eq_of_mem_reindex (e₁ ▸ hv) b.2)
  exact ⟨rfl, HEq.rfl, HEq.rfl⟩

variable (X d) in
/-- A cell of the step from `r` to `r + 1` curves in one degree: a set of `r + 1` curves with a
small finest configuration, and a colour for each. -/
structure ColouredCell (r q : ℕ) where
  /-- The curves. -/
  curves : Finset (Curve d q)
  /-- Curves which meet are one. -/
  eq_of_toFun_eq : ∀ a ∈ curves, ∀ b ∈ curves, ∀ t, a.toFun t = b.toFun t → a = b
  /-- Their finest configuration is small. -/
  isSmall : (finest curves eq_of_toFun_eq).IsSmall
  /-- There are `r + 1` curves. -/
  card_curves : curves.card = r + 1
  /-- The colours. -/
  colour : curves → C(TopologicalSimplex q, X)

/-- The configurations that a cell of the step gives are small with at most `r + 1` curves. -/
theorem ColouredCell.mem_colouredFewSub {r : ℕ} {a : SimplexCategoryᵒᵖ}
    (c : ColouredCell X d r a.unop.len) {K : (Fin d → SimplexCategory)ᵒᵖ}
    (g : K.unop ⟶ cutShape c.curves) :
    (colouredFewSub X d (r + 1)).Mem (K := K) (l := a)
      ((colouredFinest c.curves c.eq_of_toFun_eq c.colour).reindex g) := by
  change ((colouredFinest c.curves c.eq_of_toFun_eq c.colour).reindex g).uncolour.IsSmall ∧
    ((colouredFinest c.curves c.eq_of_toFun_eq c.colour).reindex g).uncolour.points.card ≤ r + 1
  rw [Coloured.uncolour_reindex, uncolour_colouredFinest]
  refine ⟨Labelled.isSmall_reindex g c.isSmall, (Labelled.card_reindex_le g _).trans ?_⟩
  rw [← Labelled.card_curves, curves_finest, c.card_curves]

/-- The map of a cell of the step into its degree. -/
def ColouredCell.map {r : ℕ} {a : SimplexCategoryᵒᵖ} (c : ColouredCell X d r a.unop.len) :
    HigherCat.representable.{0} (cutShape c.curves) ⟶
      Local.degree (colouredFewSub X d (r + 1)).toDiagram a where
  app K := (Functor.const SimplexCategoryᵒᵖ).map (TypeCat.ofHom fun g =>
    ⟨(colouredFinest c.curves c.eq_of_toFun_eq c.colour).reindex (ULift.down g),
      c.mem_colouredFewSub _⟩)
  naturality K K' h := by
    ext l g
    exact Subtype.ext (Coloured.reindex_comp _ h.unop _)

/-- In one degree the configurations with at most `r ≥ 1` curves include locally in those with
one more. -/
theorem isLocal_degreeMap_colouredFewSub {r : ℕ} (hr : 1 ≤ r) (a : SimplexCategoryᵒᵖ) :
    Local.IsLocal (Local.degreeMap
      (Local.Sub.homOfLE (colouredFewSub_le_succ (X := X) (d := d) r)) a) := by
  classical
  let α := Local.degreeMap (Local.Sub.homOfLE (colouredFewSub_le_succ (X := X) (d := d) r)) a
  have hrange : ∀ {K : (Fin d → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
      (z : ((Local.degree (colouredFewSub X d (r + 1)).toDiagram a).obj K).obj l),
      (Local.Sub.range α).Mem z ↔ (Coloured.uncolour z.1).points.card ≤ r := fun {K l} z =>
    ⟨fun ⟨x, hx⟩ => hx ▸ x.2.2, fun h => ⟨⟨z.1, z.2.1, h⟩, rfl⟩⟩
  refine Local.isLocal_degreeMap_of_cells (ι := ColouredCell X d r a.unop.len)
    _ a (fun c => c.map) (fun {K l} z => ?_) (fun {K l} c c' y y' hy e => ?_) fun c => ?_
  · by_cases hz : (Coloured.uncolour z.1).points.card ≤ r
    · exact Or.inl ((hrange z).2 hz)
    let σ : Coloured X K.unop a.unop.len := z.1
    have hs : σ.uncolour.IsSmall := z.2.1
    have hcard : σ.uncolour.points.card = r + 1 := le_antisymm z.2.2 (not_le.1 hz)
    let hT : ∀ x ∈ σ.uncolour.curves, ∀ y ∈ σ.uncolour.curves, ∀ t,
        x.toFun t = y.toFun t → x = y := fun _ hx _ hy _ h =>
      Labelled.curves_eq_of_toFun_eq hx hy h
    have hcol : ∀ b : σ.uncolour.curves, ∃ u p, (u, b.1, p) ∈ σ.points := fun b => by
      obtain ⟨p, hp⟩ := Labelled.mem_curves.1 b.2
      obtain ⟨u, hu⟩ := Coloured.mem_uncolour.1 hp
      exact ⟨u, p, hu⟩
    choose u p hu using hcol
    refine Or.inr ⟨⟨σ.uncolour.curves, hT, ?_, ?_, u⟩, ⟨σ.uncolour.cutMap⟩, Subtype.ext ?_⟩
    · intro x hx y hy hne
      rw [curves_finest] at hx hy ⊢
      exact hs x hx y hy hne
    · rw [Labelled.card_curves, hcard]
    · refine Coloured.ext_uncolour (τ := σ) ?_ fun b v w hv hw => ?_
      · exact (Coloured.uncolour_reindex _ _).trans
          ((congrArg (Labelled.reindex σ.uncolour.cutMap) uncolour_colouredFinest).trans
            σ.uncolour.reindex_cutMap)
      · have hb : b.1 ∈ σ.uncolour.curves :=
          Labelled.mem_curves.2 ⟨b.2, Coloured.mem_uncolour.2 ⟨w, hw⟩⟩
        refine (colour_eq_of_mem_reindex hv hb).trans ?_
        exact congrArg Prod.fst (σ.eq_of_toFun_eq _ (hu ⟨b.1, hb⟩) _ hw (stdSimplex.vertex 0) rfl)
  · obtain ⟨T, hT, hs, hc, u⟩ := c
    obtain ⟨T', hT', hs', hc', u'⟩ := c'
    obtain ⟨g⟩ := y
    obtain ⟨g'⟩ := y'
    have e₁ : (colouredFinest T hT u).reindex g = (colouredFinest T' hT' u').reindex g' :=
      congrArg Subtype.val e
    have hlt : r < ((finest T hT).reindex g).points.card := by
      refine not_le.1 fun h => hy ((hrange _).2 ?_)
      change ((colouredFinest T hT u).reindex g).uncolour.points.card ≤ r
      rwa [Coloured.uncolour_reindex, uncolour_colouredFinest]
    rw [← Labelled.card_curves] at hlt
    obtain ⟨rfl, hu, hg⟩ := eq_of_reindex_colouredFinest e₁
      (hc.trans_le hlt) (hc'.trans_le hlt)
    obtain rfl := eq_of_heq hu
    obtain rfl := eq_of_heq hg
    rfl
  · have hpre : Local.Sub.preimage c.map (Local.Sub.range α) =
        Local.nonSpanning (cutShape c.curves) := by
      refine Local.Sub.ext fun {K l} g => ?_
      refine (hrange _).trans ?_
      change ((colouredFinest c.curves c.eq_of_toFun_eq c.colour).reindex
        (ULift.down g)).uncolour.points.card ≤ r ↔ _
      rw [Coloured.uncolour_reindex, uncolour_colouredFinest]
      have h := isSpanning_iff_card_le c.eq_of_toFun_eq (ULift.down g)
      rw [c.card_curves, Nat.succ_le_iff] at h
      rw [← not_lt, ← h]
      exact not_forall.trans (exists_congr fun _ => not_and_or)
    obtain ⟨i, hi⟩ := c.isSmall.exists_two_le_cutShape (by
      rw [← Labelled.card_curves, curves_finest, c.card_curves]; omega)
    rw [curves_finest] at hi
    exact hpre ▸ Local.isLocal_nonSpanning hi

/-- Adding one curve is local. -/
theorem isLocal_homOfLE_colouredFewSub {r : ℕ} (hr : 1 ≤ r) :
    Local.IsLocal (Local.Sub.homOfLE (colouredFewSub_le_succ (X := X) (d := d) r)) := by
  let α := Local.Sub.homOfLE (colouredFewSub_le_succ (X := X) (d := d) r)
  have h : ∀ a, Local.IsLocal (Local.degreeMap α a) := fun a =>
    isLocal_degreeMap_colouredFewSub hr a
  exact Local.isLocal_of_degrees α h

variable (X d) in
/-- The configurations with at most one curve include locally in the small ones. -/
theorem isLocal_homOfLE_colouredSmallSub :
    Local.IsLocal (Local.Sub.homOfLE (colouredFewSub_le_colouredSmallSub (X := X) (d := d) 1)) := by
  let s := fun n => colouredFewSub X d (n + 1)
  have h := Local.Sub.isLocal_of_chain s (fun n => colouredFewSub_le_succ (n + 1))
    fun n => isLocal_homOfLE_colouredFewSub (Nat.le_add_left 1 n)
  have h₁ : Local.Sub.iUnion s ≤ colouredSmallSub X d :=
    fun _ _ _ ⟨n, hn⟩ => colouredFewSub_le_colouredSmallSub (n + 1) _ hn
  have h₂ : colouredSmallSub X d ≤ Local.Sub.iUnion s :=
    fun _ _ z hz => ⟨(Coloured.uncolour z).points.card, hz, Nat.le_succ _⟩
  have : IsIso (Local.Sub.homOfLE h₁) := ⟨Local.Sub.homOfLE h₂, rfl, rfl⟩
  have h₃ := h.comp (Local.isLocal_of_isIso (Local.Sub.homOfLE h₁))
  rw [Local.Sub.homOfLE_comp] at h₃
  exact h₃

variable (X d) in
/-- **One curve suffices**: the configurations with at most one curve include locally in all
coloured configurations. -/
theorem isLocal_colouredFewSub_ι : Local.IsLocal (colouredFewSub X d 1).ι := by
  have h : Local.IsLocal (colouredSmallSub X d).ι :=
    Local.isLocal_of_levelwise fun K => isWeakEquivalence_colouredSmallSub_ι_app K
  exact Local.Sub.isLocal_ι_of_le _ (isLocal_homOfLE_colouredSmallSub X d) h

end TangleGeneral.DimensionZero
