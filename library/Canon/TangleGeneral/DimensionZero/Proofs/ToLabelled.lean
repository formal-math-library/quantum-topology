import Canon.Lemmas.Bordism.Higher.IntSimplex
import Canon.Tangle.Higher.Empty
import Canon.Tangle.Higher.Point
import Canon.TangleGeneral.DimensionZero.Proofs.Sections
import Canon.TangleGeneral.DimensionZero.Proofs.Spread

/-!
# The labelled configuration of a tangle of dimension zero

A section of a tangle of dimension zero lies between two neighbouring intervals in each direction,
the same two at every parameter: this is its cell.  Forgetting the intervals leaves a spread
configuration, whose restriction to the standard simplex is a labelled configuration, and this is
a map of diagrams of spaces.  Intervals together with a spread configuration whose curves lie
between the intervals of their cells give back a tangle.

## Main definitions

* `TangleGeneral.DimensionZero.sectionCell`: the cell of a section of a tangle.
* `TangleGeneral.DimensionZero.toSpread`, `toSpreadHom`: the spread configuration of a tangle.
* `TangleGeneral.DimensionZero.ofSpread`: a tangle from intervals and a spread configuration.
* `TangleGeneral.DimensionZero.toLabelled`: the map to labelled configurations.

## Main results

* `TangleGeneral.DimensionZero.toSpread_ofSpread`, `eq_of_toSpread_eq`: intervals and spread
  configuration are the same as a tangle.
* `TangleGeneral.DimensionZero.restrict_toSpread_empty`, `toLabelled_point`: the values at the
  empty tangles and at the framed point.
-/

open CategoryTheory Simplicial Opposite InfinityCat HigherBord HigherTangle

noncomputable section

namespace TangleGeneral.DimensionZero

variable {k l m : ℕ} {K K' : Fin (k + 0) → SimplexCategory}
  {σ τ : TangSimplex 0 k 0 (fun i ↦ (K i).len) l}

/-- A section of a tangle lies in a gap between two neighbouring intervals in each direction, in
the same one at every parameter. -/
theorem exists_gap {p : ExtCurve (k + 0) l} (hp : p ∈ sections σ) (i : Fin (k + 0)) :
    ∃ c : Fin (K i).len, ∀ s, (σ.I i).b c.castSucc s < p.toFun s i ∧
      p.toFun s i < (σ.I i).a c.succ s := by
  classical
  let A : Finset (Fin ((K i).len + 1)) := Finset.univ.filter fun j ↦
    (σ.I i).b j (ExtSimplex.vertex 0) < p.toFun (ExtSimplex.vertex 0) i
  have hA : A.Nonempty := ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, b_zero_lt hp i _⟩⟩
  have hmem := (Finset.mem_filter.1 (A.max'_mem hA)).2
  have hne : A.max' hA ≠ Fin.last _ := fun e ↦ by
    rw [e] at hmem
    exact ((lt_a_last hp i _).trans ((σ.I i).lt _ _)).not_gt hmem
  obtain ⟨c, hc⟩ : ∃ c : Fin (K i).len, c.castSucc = A.max' hA :=
    ⟨(A.max' hA).castPred hne, Fin.castSucc_castPred _ _⟩
  refine ⟨c, fun s ↦ ⟨(b_lt_iff hp i _ _ s).1 (hc ▸ hmem), (lt_or_lt hp i _ s).resolve_right
    fun h ↦ ?_⟩⟩
  have hle := A.le_max' c.succ
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, (b_lt_iff hp i _ s _).1 h⟩)
  rw [← hc] at hle
  exact hle.not_gt Fin.castSucc_lt_succ

/-- The cell of a section of a tangle: in each direction the gap between intervals in which it
lies. -/
def sectionCell (p : {p // p ∈ sections σ}) : DeltaN.Cell K :=
  fun i ↦ (exists_gap p.2 i).choose

/-- A section lies above the interval before its cell. -/
theorem b_sectionCell_lt (p : {p // p ∈ sections σ}) (i : Fin (k + 0)) (s : ExtSimplex l) :
    (σ.I i).b (sectionCell p i).castSucc s < p.1.toFun s i :=
  ((exists_gap p.2 i).choose_spec s).1

/-- A section lies below the interval after its cell. -/
theorem lt_a_sectionCell (p : {p // p ∈ sections σ}) (i : Fin (k + 0)) (s : ExtSimplex l) :
    p.1.toFun s i < (σ.I i).a (sectionCell p i).succ s :=
  ((exists_gap p.2 i).choose_spec s).2

/-- A section lies above an interval exactly when this comes no later than the start of its
cell. -/
theorem b_lt_iff_le_sectionCell (p : {p // p ∈ sections σ}) (i : Fin (k + 0))
    (j : Fin ((K i).len + 1)) (s : ExtSimplex l) :
    (σ.I i).b j s < p.1.toFun s i ↔ j ≤ (sectionCell p i).castSucc := by
  refine ⟨fun h ↦ ?_, fun h ↦ ((σ.I i).b_mono _ _ h s).trans_lt (b_sectionCell_lt p i s)⟩
  by_contra hj
  have hle : (sectionCell p i).succ ≤ j := Fin.castSucc_lt_iff_succ_le.1 (not_le.1 hj)
  exact (((lt_a_sectionCell p i s).trans_le ((σ.I i).a_mono _ _ hle s)).trans
    ((σ.I i).lt j s)).not_gt h

/-- A section lies below an interval exactly when this comes no earlier than the end of its
cell. -/
theorem lt_a_iff_sectionCell_le (p : {p // p ∈ sections σ}) (i : Fin (k + 0))
    (j : Fin ((K i).len + 1)) (s : ExtSimplex l) :
    p.1.toFun s i < (σ.I i).a j s ↔ (sectionCell p i).succ ≤ j := by
  refine ⟨fun h ↦ ?_, fun h ↦ (lt_a_sectionCell p i s).trans_le ((σ.I i).a_mono _ _ h s)⟩
  by_contra hj
  have hle : j ≤ (sectionCell p i).castSucc := Fin.le_castSucc_iff.2 (not_le.1 hj)
  exact ((h.trans ((σ.I i).lt j s)).trans_le ((σ.I i).b_mono _ _ hle s)).not_gt
    (b_sectionCell_lt p i s)

/-- A section lies between the intervals of only one cell, even at a single parameter. -/
theorem sectionCell_eq (p : {p // p ∈ sections σ}) {c : DeltaN.Cell K}
    (h : ∀ i, ∃ s, (σ.I i).b (c i).castSucc s < p.1.toFun s i ∧
      p.1.toFun s i < (σ.I i).a (c i).succ s) : sectionCell p = c := by
  funext i
  obtain ⟨s, h₁, h₂⟩ := h i
  exact le_antisymm (Fin.succ_le_succ_iff.1 ((lt_a_iff_sectionCell_le p i _ s).1 h₂))
    (Fin.castSucc_le_castSucc_iff.1 ((b_lt_iff_le_sectionCell p i _ s).1 h₁))

/-- A later cell means strictly larger coordinates. -/
theorem toFun_lt_of_sectionCell_lt (p q : {p // p ∈ sections σ}) {i : Fin (k + 0)}
    (h : sectionCell p i < sectionCell q i) (s : ExtSimplex l) :
    p.1.toFun s i < q.1.toFun s i :=
  ((lt_a_sectionCell p i s).trans ((σ.I i).lt _ s)).trans
    ((b_lt_iff_le_sectionCell q i _ s).2 (Fin.succ_le_castSucc_iff.2 h))

/-- The spread configuration of a tangle: its sections with their cells. -/
def toSpread (σ : TangSimplex 0 k 0 (fun i ↦ (K i).len) l) : Spread K l where
  points := (sections σ).attach.map ⟨fun p ↦ (p.1, sectionCell p),
    fun _ _ e ↦ Subtype.ext (congrArg Prod.fst e)⟩
  eq_of_toFun_eq a ha b hb s e := by
    obtain ⟨p, -, rfl⟩ := Finset.mem_map.1 ha
    obtain ⟨q, -, rfl⟩ := Finset.mem_map.1 hb
    obtain rfl : p = q := Subtype.ext (eq_of_meet p.2 q.2 e)
    rfl
  lt_of_cell_lt a ha b hb i h s := by
    obtain ⟨p, -, rfl⟩ := Finset.mem_map.1 ha
    obtain ⟨q, -, rfl⟩ := Finset.mem_map.1 hb
    exact toFun_lt_of_sectionCell_lt p q h s

/-- The curves of the spread configuration of a tangle. -/
theorem mem_toSpread {a : ExtCurve (k + 0) l × DeltaN.Cell K} :
    a ∈ (toSpread σ).points ↔ ∃ h : a.1 ∈ sections σ, sectionCell ⟨a.1, h⟩ = a.2 := by
  simp only [toSpread, Finset.mem_map, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.2, rfl⟩
  · rintro ⟨h, e⟩
    exact ⟨⟨a.1, h⟩, Prod.ext rfl e⟩

/-- The curves of the spread configuration lie between the intervals of their cells. -/
theorem between_of_mem_toSpread {a : ExtCurve (k + 0) l × DeltaN.Cell K}
    (ha : a ∈ (toSpread σ).points) (i : Fin (k + 0)) (s : ExtSimplex l) :
    (σ.I i).b (a.2 i).castSucc s < a.1.toFun s i ∧
      a.1.toFun s i < (σ.I i).a (a.2 i).succ s := by
  obtain ⟨h, e⟩ := mem_toSpread.1 ha
  rw [← e]
  exact ⟨b_sectionCell_lt ⟨a.1, h⟩ i s, lt_a_sectionCell ⟨a.1, h⟩ i s⟩

/-- A tangle of dimension zero is determined by its intervals and its spread configuration. -/
theorem eq_of_toSpread_eq (hI : σ.I = τ.I) (h : toSpread σ = toSpread τ) : σ = τ := by
  classical
  have key : ∀ ρ : TangSimplex 0 k 0 (fun i ↦ (K i).len) l,
      sections ρ = (toSpread ρ).points.image Prod.fst := fun ρ ↦ by
    ext p
    simp only [Finset.mem_image, mem_toSpread]
    exact ⟨fun hp ↦ ⟨(p, sectionCell ⟨p, hp⟩), ⟨hp, rfl⟩, rfl⟩, fun ⟨a, ⟨ha, _⟩, e⟩ ↦ e ▸ ha⟩
  exact eq_of_sections_eq hI (by rw [key σ, key τ, h])

section OfSpread

variable (I : ∀ i, IntSimplex (K i).len l) (S : Spread K l)
  (hS : ∀ a ∈ S.points, ∀ i s,
    (I i).b (a.2 i).castSucc s < a.1.toFun s i ∧ a.1.toFun s i < (I i).a (a.2 i).succ s)

open scoped Classical in
/-- The tangle with given intervals and the curves of a spread configuration that lie between the
intervals of their cells. -/
def ofSpread : TangSimplex 0 k 0 (fun i ↦ (K i).len) l :=
  ofSections (T := S.points.image Prod.fst) I
    (fun p hp s i ↦ by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
      exact ⟨((I i).a_lt_b_of_le (Fin.zero_le _) s).trans (hS a ha i s).1,
        (hS a ha i s).2.trans ((I i).a_lt_b_of_le (Fin.le_last _) s)⟩)
    (fun p hp i j s ↦ by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
      rcases le_or_gt j (a.2 i).castSucc with h | h
      · exact Or.inr (((I i).b_mono _ _ h s).trans_lt (hS a ha i s).1)
      · exact Or.inl ((hS a ha i s).2.trans_le
          ((I i).a_mono _ _ (Fin.castSucc_lt_iff_succ_le.1 h) s)))
    fun p hp q hq s e ↦ by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hq
      rw [S.eq_of_toFun_eq a ha b hb s e]

/-- The tangle of intervals and a spread configuration has this configuration. -/
theorem toSpread_ofSpread : toSpread (ofSpread I S hS) = S := by
  classical
  have hsec : sections (ofSpread I S hS) = S.points.image Prod.fst := sections_ofSections ..
  refine Spread.ext (Finset.ext fun a ↦ ?_)
  rw [mem_toSpread]
  constructor
  · rintro ⟨h, e⟩
    obtain ⟨b, hb, hba⟩ := Finset.mem_image.1 (hsec ▸ h)
    have hcell : sectionCell (σ := ofSpread I S hS) ⟨a.1, h⟩ = b.2 :=
      sectionCell_eq _ fun i ↦ ⟨ExtSimplex.vertex 0, by
        have := hS b hb i (ExtSimplex.vertex 0)
        rw [hba] at this
        exact this⟩
    rwa [show a = b from Prod.ext hba.symm (e.symm.trans hcell)]
  · intro ha
    exact ⟨hsec ▸ Finset.mem_image_of_mem _ ha,
      sectionCell_eq _ fun i ↦ ⟨ExtSimplex.vertex 0, hS a ha i _⟩⟩

end OfSpread

/-- Forgetting the intervals commutes with restriction along maps of simplices. -/
theorem toSpread_spatial (σ : TangSimplex 0 k 0 (fun i ↦ (K i).len) l)
    (f : Fin (m + 1) → Fin (l + 1)) : toSpread (σ.spatial f) = (toSpread σ).spatial f := by
  classical
  refine Spread.ext (Finset.ext fun a ↦ ?_)
  simp only [mem_toSpread, Spread.mem_spatial]
  have key : ∀ (p : {p // p ∈ sections σ}) (h : p.1.spatial f ∈ sections (σ.spatial f)),
      sectionCell (σ := σ.spatial f) ⟨p.1.spatial f, h⟩ = sectionCell p := fun p h ↦
    sectionCell_eq _ fun i ↦ ⟨ExtSimplex.vertex 0,
      b_sectionCell_lt p i (ExtSimplex.map f (ExtSimplex.vertex 0)),
      lt_a_sectionCell p i (ExtSimplex.map f (ExtSimplex.vertex 0))⟩
  constructor
  · rintro ⟨h, e⟩
    obtain ⟨p, hp, hpa⟩ := Finset.mem_image.1 ((sections_spatial σ f) ▸ h)
    obtain ⟨a₁, a₂⟩ := a
    obtain rfl : p.spatial f = a₁ := hpa
    exact ⟨p, ⟨hp, (key ⟨p, hp⟩ h).symm.trans e⟩, rfl⟩
  · rintro ⟨c, ⟨hc, e⟩, hca⟩
    obtain ⟨a₁, a₂⟩ := a
    obtain rfl : c.spatial f = a₁ := hca
    exact ⟨sections_spatial σ f ▸ Finset.mem_image_of_mem _ hc, (key ⟨c, hc⟩ _).trans e⟩

/-- Forgetting the intervals and restricting to the standard simplex turns a choice of intervals
into the relabelling of cells. -/
theorem restrict_toSpread_reindex (g : K' ⟶ K)
    (σ : TangSimplex 0 k 0 (fun i ↦ (K i).len) l) :
    (toSpread (σ.reindex fun i ↦ (g i).toOrderHom :
        TangSimplex 0 k 0 (fun i ↦ (K' i).len) l)).restrict =
      (toSpread σ).restrict.reindex g := by
  refine Labelled.ext (Finset.ext fun a ↦ ?_)
  simp only [Labelled.mem_reindex, Spread.mem_restrict, mem_toSpread,
    DeltaN.cutCell_eq_some_iff]
  let σ' : TangSimplex 0 k 0 (fun i ↦ (K' i).len) l := σ.reindex fun i ↦ (g i).toOrderHom
  constructor
  · rintro ⟨c, ⟨h, e⟩, hca⟩
    have h' : c ∈ sections σ := mem_sections.2 fun s ↦ (mem_sections.1 h s).1
    refine ⟨sectionCell ⟨c, h'⟩, ⟨c, ⟨h', rfl⟩, hca⟩, fun i ↦ ⟨?_, ?_⟩⟩
    · exact (b_lt_iff_le_sectionCell ⟨c, h'⟩ i _ (ExtSimplex.vertex 0)).1
        (e ▸ b_sectionCell_lt (σ := σ') ⟨c, h⟩ i _)
    · exact (lt_a_iff_sectionCell_le ⟨c, h'⟩ i _ (ExtSimplex.vertex 0)).1
        (e ▸ lt_a_sectionCell (σ := σ') ⟨c, h⟩ i _)
  · rintro ⟨q, ⟨c, ⟨h', hcq⟩, hca⟩, hq⟩
    rw [← hcq] at hq
    have hbtw : ∀ i s,
        (σ.I i).b ((g i).toOrderHom (a.2 i).castSucc) s < c.toFun s i ∧
          c.toFun s i < (σ.I i).a ((g i).toOrderHom (a.2 i).succ) s := fun i s ↦
      ⟨(b_lt_iff_le_sectionCell ⟨c, h'⟩ i _ s).2 (hq i).1,
        (lt_a_iff_sectionCell_le ⟨c, h'⟩ i _ s).2 (hq i).2⟩
    have h : c ∈ sections σ' := mem_sections.2 fun s ↦ ⟨mem_sections.1 h' s, fun i ↦
      ⟨((σ'.I i).a_lt_b_of_le (Fin.zero_le _) s).trans (hbtw i s).1,
        (hbtw i s).2.trans ((σ'.I i).a_lt_b_of_le (Fin.le_last _) s)⟩⟩
    exact ⟨c, ⟨h, sectionCell_eq _ fun i ↦ ⟨ExtSimplex.vertex 0, hbtw i _⟩⟩, hca⟩

/-- Forgetting intervals, as a map of simplicial sets at a multi-index. -/
def toSpreadHom (K : Fin (k + 0) → SimplexCategory) : (Tang 0 k 0).obj (op K) ⟶ spread K where
  app L := TypeCat.ofHom fun σ ↦ toSpread σ
  naturality L L' f := by
    ext σ : 3
    exact toSpread_spatial σ f.unop.toOrderHom

/-- **The map from the tangles of dimension zero to the labelled configurations**: forget the
intervals and restrict to the standard simplex. -/
def toLabelled (k : ℕ) : Tang 0 k 0 ⟶ labelled (k + 0) where
  app K := toSpreadHom K.unop ≫ spreadRestrict K.unop
  naturality K K' g := by
    ext L σ : 4
    exact restrict_toSpread_reindex g.unop σ

/-- The empty tangles go to the configuration without points. -/
theorem restrict_toSpread_empty (I : ∀ i, IntSimplex (K i).len l) :
    (toSpread (TangSimplex.empty 0 I : TangSimplex 0 k 0 (fun i ↦ (K i).len) l)).restrict =
      Labelled.empty K l := by
  refine Labelled.ext (Finset.eq_empty_of_forall_notMem fun a ha ↦ ?_)
  obtain ⟨c, hc, -⟩ := Spread.mem_restrict.1 ha
  obtain ⟨h, -⟩ := mem_toSpread.1 hc
  exact (mem_sections.1 h (ExtSimplex.vertex 0)).elim

/-- The framed point goes to the constant curve at the origin in the only cell. -/
theorem toLabelled_point (k : ℕ) :
    ((toLabelled k).app (op (HigherCat.cellIndex (k + 0) k))).app (op ⦋0⦌) (Tang.point 0 k 0) =
      Labelled.single (Curve.const 0 0)
        (fun i ↦ ⟨0, by simp [HigherCat.cellIndex]⟩ :
          DeltaN.Cell (HigherCat.cellIndex (k + 0) k)) := by
  refine Labelled.ext (Finset.ext fun a ↦ ?_)
  let K₀ := HigherCat.cellIndex (k + 0) k
  let σ : TangSimplex 0 k 0 (fun i ↦ (K₀ i).len) 0 := TangSimplex.point 0 k 0 _ 0
  change a ∈ (toSpread σ).restrict.points ↔ a ∈ ({_} : Finset _)
  have hlen : ∀ i, (K₀ i).len = 1 := fun i ↦ by
    simp [K₀, HigherCat.cellIndex, show (i : ℕ) < k from i.2]
  have hcell : ∀ c c' : DeltaN.Cell K₀, c = c' := fun c c' ↦ funext fun i ↦ Fin.ext (by
    have h₁ := (c i).2
    have h₂ := (c' i).2
    have h₃ := hlen i
    omega)
  have horigin : (⟨fun _ ↦ 0, ExtSimplex.isSmooth_const 0⟩ : ExtCurve (k + 0) 0) ∈ sections σ := by
    refine mem_sections.2 fun s ↦ ⟨rfl, fun _ ↦ rfl, fun i ↦ ?_⟩
    simp only [standardIntervals, ExtCurve.point, Pi.zero_apply, Fin.val_zero, Fin.val_last]
    exact ⟨by norm_num, by rw [hlen]; norm_num⟩
  have honly : ∀ p ∈ sections σ, ∀ s, p.toFun s = 0 := fun p hp s ↦
    funext fun i ↦ (mem_sections.1 hp s).2.1 i
  simp only [Spread.mem_restrict, mem_toSpread, Finset.mem_singleton]
  constructor
  · rintro ⟨c, ⟨h, -⟩, hca⟩
    refine Prod.ext ?_ (hcell _ _)
    rw [← hca]
    exact Curve.ext (funext fun t ↦ honly c h _)
  · rintro rfl
    exact ⟨_, ⟨horigin, hcell _ _⟩, Curve.ext rfl⟩

end TangleGeneral.DimensionZero
