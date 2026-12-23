import Canon.TangleGeneral.DimensionOne.Proofs.Halves.FaceEnds
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.OuterConfigurations
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Overlap

/-!
# The overlap of the halves in two colours

Outside the interiors of its halves the zigzag is vertical.  At an outer time a half leaves its
strand alone and at the middle time also the two ends of its extremum: one strand, or the three
strands of the middle, with their colours.  So on their overlap the halves move in the shifted
faces, and the two colours of these are those of the outer part of the shape.

## Main results

* `TangleGeneral.DimensionOne.whiskerRight_outerConfigurations`: the two colours agree there.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat HigherBord HigherTangle
open TangleGeneral.DimensionZero
open TangleGeneral.Generation (forgetSign edgeTime edgeTime_const signedTurnsVal)
open TangleGeneral.Labels (LabelledSimplex)
open TangleGeneral.Local (Sub)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k l : ℕ}

/-- A place on the line of the ends which a point of a half leaves. -/
def endPlace (b e₀ e sgn : Bool) : ℝ :=
  halfPlace b e₀ sgn +
    endFactor (if e₀ then Sum.inr b else Sum.inl sgn) e * if e₀ then 1 / 4 else 1 / 8

variable (γ : C(ExtSimplex l, Generation.Turn 0 k × Bool))
  (hγ : ExtSimplex.IsSmooth fun s ↦ Generation.startVector (γ s).1) (b : Bool)
  {K : Fin (k + 1) → SimplexCategory}
  (g : K ⟶ HigherCat.cellIndex (k + (0 + 1)) (k + (0 + 1)))

/-- The two points of a half in selected intervals. -/
abbrev selectedHalf : LabelledSimplex (withRadius (halfPlanes k))
    (fun i : Fin (k + 0) ↦ (K i.castSucc).len) l :=
  (halfPair γ hγ b).reindex fun i ↦ (selectSpace g i).toOrderHom

/-- A point of a selected half is one of the two, with its colour and radius. -/
theorem exists_halfCurve_eq (p : HalfPoint (selectedHalf γ hγ b g)) :
    ∃ e₀, p.1 = halfCurve γ hγ b e₀ ∧
      pointColour p = (halfColour γ b e₀ (ExtSimplex.vertex 0)).1 ∧
      ∀ (hm : HasMargins (K := fun i ↦ K i.castSucc) (selectedHalf γ hγ b g).I
          (toColouredSpread (selectedHalf γ hγ b g))) (s : ExtSimplex l),
        pointRadius hm p s.1 = (halfColour γ b e₀ s).2 := by
  obtain ⟨c, hc⟩ := exists_mem_of_mem_reindex (halfPair γ hγ b) (selectSpace g)
    (mk_mem_toColouredSpread p)
  rw [toColouredSpread_halfPair] at hc
  obtain ⟨e₀, he⟩ := mem_cubeColoured.1 hc
  obtain ⟨hcol, hc⟩ := Prod.ext_iff.1 he
  refine ⟨e₀, (Prod.ext_iff.1 hc).1.symm, ?_, fun hm s ↦ ?_⟩
  · exact (congrArg (fun f : C(ExtSimplex l, HalfColour × ℝ) ↦ (f (ExtSimplex.vertex 0)).1)
      hcol).symm
  · rw [pointRadius_apply]
    exact (congrArg (fun f : C(ExtSimplex l, HalfColour × ℝ) ↦ (f s).2) hcol).symm

variable {g}

/-- When every direction of the space is selected whole the boxes hold the cube. -/
theorem mem_boxFamily_select (h : ∀ i : Fin (k + 0), Function.Surjective (g i.castSucc).toOrderHom)
    {y : Fin (k + 0) → ℝ} (hy : ∀ i, abs (y i) < 1) (s : ExtSimplex l) :
    (y, s) ∈ boxFamily fun i : Fin (k + 0) ↦
      (standardIntervals 1 l).reindex (selectSpace g i).toOrderHom := by
  intro i
  have hs : Function.Surjective (select g i.castSucc) := fun t ↦ by
    obtain ⟨x, e⟩ := h i (Fin.cast (congrArg (· + 1) (len_cellTop i.castSucc)).symm t)
    exact ⟨x, Fin.ext (congrArg Fin.val e :)⟩
  obtain ⟨x₀, h₀⟩ := hs 0
  obtain ⟨x₁, h₁⟩ := hs 1
  have e₀ : select g i.castSucc 0 = 0 :=
    le_antisymm (((select g i.castSucc).monotone (Fin.zero_le x₀)).trans_eq h₀) (Fin.zero_le _)
  have e₁ : select g i.castSucc (Fin.last _) = 1 :=
    le_antisymm (Fin.le_last (n := 1) _)
      (h₁.ge.trans ((select g i.castSucc).monotone (Fin.le_last x₁)))
  obtain ⟨h₂, h₃⟩ := abs_lt.1 (hy i)
  change (standardIntervals 1 l).a (select g i.castSucc 0) s < y i ∧
    y i < (standardIntervals 1 l).b (select g i.castSucc (Fin.last _)) s
  rw [e₀, e₁]
  constructor <;> simp [standardIntervals] <;> linarith

/-- The sign at every parameter is that of the first vertex. -/
theorem snd_eq_vertex (s : ExtSimplex l) : (γ s).2 = (γ (ExtSimplex.vertex 0)).2 :=
  have := ExtSimplex.preconnectedSpace l
  PreconnectedSpace.constant inferInstance (continuous_snd.comp γ.continuous)

variable {L : SimplexCategory} (θ : (signedTurns k).obj (op L))

/-- The turns of the halves of signed turns. -/
abbrev halfTurns : Directions k L.len :=
  turnDirections ((forgetSign 0 k).app (op L) θ)

variable {θ} in
/-- **An end of a point of a half is its place on the line.** -/
theorem endPoint_selectedHalf {p : HalfPoint (selectedHalf (signedTurnsVal θ) θ.2 b g)}
    (hm : HasMargins (K := fun i ↦ K i.castSucc) (selectedHalf (signedTurnsVal θ) θ.2 b g).I
      (toColouredSpread (selectedHalf (signedTurnsVal θ) θ.2 b g))) {e₀ : Bool}
    (h₁ : p.1 = halfCurve (signedTurnsVal θ) θ.2 b e₀)
    (h₂ : pointColour p = (halfColour (signedTurnsVal θ) b e₀ (ExtSimplex.vertex 0)).1)
    (h₃ : ∀ s, pointRadius hm p s.1 = (halfColour (signedTurnsVal θ) b e₀ s).2) (e : Bool)
    (s : ExtSimplex L.len) :
    (endPoint hm (halfTurns θ) (p, e)).toFun s =
      endPlace b e₀ e (signedTurnsVal θ (ExtSimplex.vertex 0)).2 • (halfTurns θ).curve.toFun s := by
  funext i
  change p.1.toFun s i + endFactor (pointColour p) e * pointRadius hm p s.1 * _ = _
  rw [h₁, h₂, h₃]
  change halfPlace b e₀ (signedTurnsVal θ s).2 * (halfTurns θ).curve.toFun s i + _ = _
  rw [snd_eq_vertex (signedTurnsVal θ) s]
  cases e₀ <;> simp [endPlace, halfColour, endFactor]
  ring

/-- The time of the long cell at a time of a half. -/
def longTime (b : Bool) (t : Fin 2) : Fin 3 :=
  ⟨(t : ℕ) + if b then 0 else 1, by split_ifs <;> omega⟩

/-- A point of a half leaves an end at a time. -/
def KeepAt (b : Bool) (t : Fin 2) (e₀ e : Bool) : Prop :=
  if e₀ then t = (if b then 1 else 0) else e = true

/-- **The ends which the halves leave are the outer points**, place for place and colour for
colour. -/
theorem endPlace_spec (b : Bool) (t : Fin 2) (sgn : Bool) :
    (longTime b t = 1 → ∀ j : Fin 3, ∃ e₀ e, KeepAt b t e₀ e ∧
        endPlace b e₀ e sgn = middleCoefficient j ∧
        endsColour (if e₀ then Sum.inr b else Sum.inl sgn) e = if j = 1 then !sgn else sgn) ∧
      (longTime b t = 1 → ∀ e₀ e, KeepAt b t e₀ e →
        ∃ j, endPlace b e₀ e sgn = middleCoefficient j) ∧
      (longTime b t ≠ 1 → ∀ e₀ e, KeepAt b t e₀ e → e₀ = false ∧
        endPlace b e₀ e sgn = (((longTime b t : Fin 3) : ℕ) - 1 : ℝ) * (signOf sgn / 2)) := by
  refine ⟨fun h j ↦ ?_, fun h e₀ e he ↦ ?_, fun h e₀ e he ↦ ?_⟩
  · fin_cases t <;> cases b <;> simp [longTime, Fin.ext_iff] at h <;> fin_cases j <;> cases sgn <;>
    solve
    | refine ⟨false, true, ?_, ?_, ?_⟩ <;> norm_num [KeepAt, endPlace, halfPlace, endFactor,
        signOf, middleCoefficient, endsColour]
    | refine ⟨true, true, ?_, ?_, ?_⟩ <;> norm_num [KeepAt, endPlace, halfPlace, endFactor,
        signOf, middleCoefficient, endsColour]
    | refine ⟨true, false, ?_, ?_, ?_⟩ <;> norm_num [KeepAt, endPlace, halfPlace, endFactor,
        signOf, middleCoefficient, endsColour]
  · fin_cases t <;> cases b <;> simp [longTime, Fin.ext_iff] at h <;> cases sgn <;> cases e₀ <;>
      cases e <;> simp [KeepAt] at he <;>
    solve
    | refine ⟨0, ?_⟩; norm_num [endPlace, halfPlace, endFactor, signOf, middleCoefficient]
    | refine ⟨1, ?_⟩; norm_num [endPlace, halfPlace, endFactor, signOf, middleCoefficient]
    | refine ⟨2, ?_⟩; norm_num [endPlace, halfPlace, endFactor, signOf, middleCoefficient]; rfl
  · fin_cases t <;> cases b <;> simp [longTime, Fin.ext_iff] at h <;> cases e₀ <;>
      simp [KeepAt] at he <;> subst_vars <;> cases sgn <;>
      norm_num [endPlace, halfPlace, endFactor, signOf, longTime]

variable {θ} in
/-- **The colours of the ends of a half are those of the outer part.** -/
theorem endsConfiguration_selectedHalf
    (hm : HasMargins (K := fun i ↦ K i.castSucc) (selectedHalf (signedTurnsVal θ) θ.2 b g).I
      (toColouredSpread (selectedHalf (signedTurnsVal θ) θ.2 b g)))
    {a : SimplexCategory} {ψ : a ⟶ ⦋1⦌} {t : Fin 2} (hψ : ∀ x, ψ.toOrderHom x = t)
    (hs : ∀ i : Fin (k + 0), Function.Surjective (g i.castSucc).toOrderHom)
    (hu : ∀ s, ∑ i, (halfTurns θ).curve.toFun s i ^ 2 = 1) :
    (outerPoints (halfTurns θ) (longTime b t) (ContinuousMap.snd.comp (signedTurnsVal θ))
        (SimplexCategory.const L ⦋1⦌ 0)).reindex (fun i ↦ (selectSpace g i).toOrderHom) =
      endsConfiguration hm (halfTurns θ) hu ψ := by
  obtain ⟨h_mid, h_mid', h_side⟩ :=
    endPlace_spec b t (signedTurnsVal θ (ExtSimplex.vertex 0)).2
  have hkeep : ∀ (p : HalfPoint (selectedHalf (signedTurnsVal θ) θ.2 b g)) e₀ e,
      pointColour p = (halfColour (signedTurnsVal θ) b e₀ (ExtSimplex.vertex 0)).1 →
        (EndKeep ψ (pointColour p) e ↔ KeepAt b t e₀ e) := fun p e₀ e h ↦ by
    rw [h]
    cases e₀
    · simp [halfColour, EndKeep, KeepAt]
    · cases b <;> simp [halfColour, EndKeep, KeepAt, hψ]
  have point : ∀ e₀, ∃ p : HalfPoint (selectedHalf (signedTurnsVal θ) θ.2 b g),
      p.1 = halfCurve (signedTurnsVal θ) θ.2 b e₀ := fun e₀ ↦
    ⟨⟨halfCurve (signedTurnsVal θ) θ.2 b e₀, mem_sections.2 fun s ↦
      ⟨(mem_cellPoints_M (a := withRadius (halfPlanes k)) _ _ _).2 ⟨e₀, rfl⟩,
        mem_boxFamily_select hs (fun i ↦ abs_halfCurve_lt_one _ _ b e₀ s i) s⟩⟩, rfl⟩
  have hend : ∀ p : HalfPoint (selectedHalf (signedTurnsVal θ) θ.2 b g), ∃ e₀,
      p.1 = halfCurve (signedTurnsVal θ) θ.2 b e₀ ∧
      pointColour p = (halfColour (signedTurnsVal θ) b e₀ (ExtSimplex.vertex 0)).1 ∧
      ∀ e s, (endPoint hm (halfTurns θ) (p, e)).toFun s =
        endPlace b e₀ e (signedTurnsVal θ (ExtSimplex.vertex 0)).2 •
          (halfTurns θ).curve.toFun s := fun p ↦ by
    obtain ⟨e₀, h₁, h₂, h₃⟩ := exists_halfCurve_eq _ _ b g p
    exact ⟨e₀, h₁, h₂, endPoint_selectedHalf b hm h₁ h₂ (h₃ hm)⟩
  have hpoint : ∀ e₀ e, KeepAt b t e₀ e → ∃ p : HalfPoint (selectedHalf (signedTurnsVal θ) θ.2 b g),
      EndKeep ψ (pointColour p) e ∧
      pointColour p = (halfColour (signedTurnsVal θ) b e₀ (ExtSimplex.vertex 0)).1 ∧
      ∀ s, (endPoint hm (halfTurns θ) (p, e)).toFun s =
        endPlace b e₀ e (signedTurnsVal θ (ExtSimplex.vertex 0)).2 •
          (halfTurns θ).curve.toFun s := fun e₀ e he ↦ by
    obtain ⟨p, hp⟩ := point e₀
    obtain ⟨e₀', h₁, h₂, h₃⟩ := hend p
    obtain rfl : e₀ = e₀' :=
      halfCurve_injective _ _ b (ExtSimplex.vertex 0)
        (congrArg (fun c : ExtCurve (k + 0) L.len ↦ c.toFun (ExtSimplex.vertex 0))
          (hp.symm.trans h₁))
    exact ⟨p, (hkeep p e₀ e h₂).2 he, h₂, h₃ e⟩
  have hside : longTime b t ≠ 1 → ∀ e₀ e, KeepAt b t e₀ e → ∀ s,
      sideCoefficient (longTime b t) (ContinuousMap.snd.comp (signedTurnsVal θ))
        (SimplexCategory.const L ⦋1⦌ 0) s =
      endPlace b e₀ e (signedTurnsVal θ (ExtSimplex.vertex 0)).2 := fun h e₀ e he s ↦ by
    rw [(h_side h e₀ e he).2, sideCoefficient, edgeTime_const, firstSign]
    simp
  refine LabelledSimplex.ext_label (PBordSimplex.ext ?_ (Set.ext fun z ↦ ?_)) fun q hq hq' ↦ ?_
  · change (fun i ↦ ((outerPoints _ _ _ _).I i).reindex _) = _
    rw [outerPoints_I]
    rfl
  · rw [mem_endsConfiguration_M]
    constructor
    · rintro ⟨hz, -⟩
      change z ∈ (outerPoints _ _ _ _).M at hz
      rw [outerPoints] at hz
      split_ifs at hz with h
      · obtain ⟨j, hj⟩ := (mem_cellPoints_M (a := basePlanes k Bool) _ _ _).1 hz
        obtain ⟨e₀, e, he, hc, -⟩ := h_mid h j
        obtain ⟨p, hp, -, h₃⟩ := hpoint e₀ e he
        exact ⟨(p, e), hp, hj.trans ((h₃ z.2.2).trans (congrArg (· • _) hc)).symm⟩
      · obtain ⟨j, hj⟩ := (mem_cellPoints_M (a := basePlanes k Bool) _ _ _).1 hz
        obtain ⟨p, hp, -, h₃⟩ := hpoint false true (by simp [KeepAt])
        exact ⟨(p, true), hp, hj.trans ((h₃ z.2.2).trans
          (congrArg (· • _) (hside h false true (by simp [KeepAt]) z.2.2).symm)).symm⟩
    · rintro ⟨⟨p, e⟩, hp, hz⟩
      obtain ⟨e₀, -, h₂, h₃⟩ := hend p
      have he := (hkeep p e₀ e h₂).1 hp
      refine ⟨?_, ?_⟩
      · change z ∈ (outerPoints _ _ _ _).M
        rw [outerPoints]
        split_ifs with h
        · obtain ⟨j, hj⟩ := h_mid' h e₀ e he
          exact (mem_cellPoints_M (a := basePlanes k Bool) _ _ _).2
            ⟨j, hz.trans ((h₃ e z.2.2).trans (congrArg (· • _) hj))⟩
        · exact (mem_cellPoints_M (a := basePlanes k Bool) _ _ _).2
            ⟨(), hz.trans ((h₃ e z.2.2).trans
            (congrArg (· • _) (hside h e₀ e he z.2.2).symm))⟩
      · change z.2 ∈ boxFamily fun i ↦ ((outerPoints _ _ _ _).I i).reindex _
        rw [outerPoints_I]
        exact (endsConfiguration hm (halfTurns θ) hu ψ).subset_box z
          ((mem_endsConfiguration_M hm _ hu ψ z).2 ⟨(p, e), hp, hz⟩)
  · have hq₀ : q.1 ∈ fibre (outerPoints (halfTurns θ) (longTime b t)
        (ContinuousMap.snd.comp (signedTurnsVal θ)) (SimplexCategory.const L ⦋1⦌ 0)).M q.2 := hq.1
    change (outerPoints _ _ _ _).label ⟨q, hq₀⟩ = _
    have key : ∀ (σ : LabelledSimplex (basePlanes k Bool) (fun _ ↦ 1) L.len)
        (h : outerPoints (halfTurns θ) (longTime b t) (ContinuousMap.snd.comp (signedTurnsVal θ))
          (SimplexCategory.const L ⦋1⦌ 0) = σ),
        ∃ h' : q.1 ∈ fibre σ.M q.2, (outerPoints (halfTurns θ) (longTime b t)
          (ContinuousMap.snd.comp (signedTurnsVal θ)) (SimplexCategory.const L ⦋1⦌ 0)).label
            ⟨q, hq₀⟩ = σ.label ⟨q, h'⟩ := by
      rintro _ rfl
      exact ⟨hq₀, rfl⟩
    have hsgn : ∀ s, (ContinuousMap.snd.comp (signedTurnsVal θ)) s =
        (signedTurnsVal θ (ExtSimplex.vertex 0)).2 := snd_eq_vertex (signedTurnsVal θ)
    by_cases h : longTime b t = 1
    · obtain ⟨h', e'⟩ := key _ (if_pos h)
      obtain ⟨j, hj⟩ := (mem_cellPoints_M (a := basePlanes k Bool) _ _ _).1 h'
      obtain ⟨e₀, e, he, hc, hcol⟩ := h_mid h j
      obtain ⟨p, hp, h₂, h₃⟩ := hpoint e₀ e he
      refine e'.trans ((cellPoints_label _ _ ⟨q, h'⟩ hj).trans (Eq.trans ?_
        (endsConfiguration_label hm _ hu ψ (x := (p, e)) hp ⟨q, hq'⟩
          (hj.trans ((h₃ q.2).trans (congrArg (· • _) hc)).symm)).symm))
      change (if j = 1 then !((ContinuousMap.snd.comp (signedTurnsVal θ)) q.2)
        else (ContinuousMap.snd.comp (signedTurnsVal θ)) q.2) = _
      rw [hsgn, h₂, ← hcol]
      cases e₀ <;> rfl
    · obtain ⟨h', e'⟩ := key _ (if_neg h)
      obtain ⟨j, hj⟩ := (mem_cellPoints_M (a := basePlanes k Bool) _ _ _).1 h'
      obtain ⟨p, hp, h₂, h₃⟩ := hpoint false true (by simp [KeepAt])
      refine e'.trans ((cellPoints_label _ _ ⟨q, h'⟩ hj).trans (Eq.trans ?_
        (endsConfiguration_label hm _ hu ψ (x := (p, true)) hp ⟨q, hq'⟩
          (hj.trans ((h₃ q.2).trans
            (congrArg (· • _) (hside h false true (by simp [KeepAt]) q.2).symm)).symm)).symm))
      rw [h₂]
      exact hsgn q.2

/-- On the overlap a half misses an end of the space or stands at one time. -/
theorem exists_time_of_mem_halfOverlap {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} {b : Bool} {g : K.unop ⟶ HigherCat.cellIndex (k + 1) (k + 1)}
    (hz : (halfOverlap k).Mem (K := K) (l := L) ⟨b, ULift.up g⟩) :
    (∃ i : Fin k, ¬ Function.Surjective (g i.castSucc).toOrderHom) ∨
      ∀ x, select g (Fin.last k) x = select g (Fin.last k) 0 := by
  rcases hz with ⟨-, ⟨i, hi⟩ | hz⟩ | ⟨hz, -⟩
  · refine Or.inl ⟨i, fun hs ↦ hi fun y ↦ ?_⟩
    have hy := y.isLt
    have hlen := len_longCell_castSucc k i
    obtain ⟨x, hx⟩ := hs ⟨y, by rw [len_cellTop]; omega⟩
    refine ⟨x, Fin.ext ?_⟩
    change ((g i.castSucc).toOrderHom x : ℕ) + halfShift k b i.castSucc = (y : ℕ)
    rw [hx, halfShift, if_neg fun h ↦ (Fin.castSucc_lt_last i).ne h.1, add_zero]
  · refine Or.inr fun x ↦ Fin.ext ?_
    have h := congrArg Fin.val (hz x 0)
    change ((g (Fin.last k)).toOrderHom x : ℕ) + _ = ((g (Fin.last k)).toOrderHom 0 : ℕ) + _ at h
    exact Nat.add_right_cancel h
  · refine Or.inr fun x ↦ Fin.ext ?_
    have h₁ := (select g (Fin.last k) x).isLt
    have h₂ := (select g (Fin.last k) 0).isLt
    have hx : (select g (Fin.last k) x : ℕ) + halfShift k b (Fin.last k) ≠ 1 := hz x
    have h₀ : (select g (Fin.last k) 0 : ℕ) + halfShift k b (Fin.last k) ≠ 1 := hz 0
    cases b <;> simp [halfShift] at hx h₀ <;> omega

/-- The selection of a half is shifted. -/
theorem spaceSelect_halfSelection {K : Fin (k + 1) → SimplexCategory} (b : Bool)
    (g : K ⟶ HigherCat.cellIndex (k + 1) (k + 1)) :
    spaceSelect (g ≫ halfSelection k b) = fun i ↦ (selectSpace g i).toOrderHom := by
  refine funext fun i ↦ OrderHom.ext _ _ (funext fun x ↦ Fin.ext ?_)
  change ((g i.castSucc).toOrderHom x : ℕ) + halfShift k b i.castSucc = _
  rw [halfShift, if_neg fun h ↦ (Fin.castSucc_lt_last (show Fin k from i)).ne h.1, add_zero]
  rfl

variable (k) in
/-- **The two colours of the overlap are those of the outer part of the shape.** -/
theorem whiskerRight_outerConfigurations :
    Functor.whiskerRight (Sub.lift ((halfOverlap k).ι ≫ halfPiecesMap k) (birthShapeOuter k)
        fun z ↦ z.2) (tensorRight (signedTurns k)) ≫ outerConfigurations k =
      overParameter (overlapFaces k) ≫ faceEnds k := by
  refine diagram_hom_ext fun K L z ↦ ?_
  obtain ⟨⟨⟨b, ⟨g⟩⟩, hz⟩, θ⟩ := z
  change outerValue (g ≫ halfSelection k b) _ θ = faceValue _ _ _
  refine Prod.ext ?_ ?_
  · change (outerPoints (halfTurns θ) (timeSelect (g ≫ halfSelection k b) 0) _ _).reindex
        (spaceSelect (g ≫ halfSelection k b)) =
      endsConfiguration _ (halfTurns θ) _ (SimplexCategory.Hom.mk (select g (Fin.last (k + 0))))
    rw [spaceSelect_halfSelection]
    by_cases hsp : ∃ i : Fin k, ¬ Function.Surjective (g i.castSucc).toOrderHom
    · obtain ⟨i, hi⟩ := hsp
      have empty : ∀ x : Total 0 (k + 0) L.unop.len,
          x ∉ ((outerPoints (halfTurns θ) (timeSelect (g ≫ halfSelection k b) 0)
            (ContinuousMap.snd.comp (signedTurnsVal θ))
            (SimplexCategory.const L.unop ⦋1⦌ 0)).reindex
              fun j ↦ (selectSpace g j).toOrderHom).M := by
        rintro x ⟨h₀, hbox⟩
        change x.2 ∈ boxFamily fun j ↦ ((outerPoints _ _ _ _).I j).reindex _ at hbox
        rw [outerPoints_I] at hbox
        have habs : abs (x.2.1 i) < 1 := by
          change x ∈ (outerPoints _ _ _ _).M at h₀
          rw [outerPoints] at h₀
          split_ifs at h₀ <;>
          · obtain ⟨j, e⟩ := (mem_cellPoints_M (a := basePlanes k Bool) _ _ _).1 h₀
            rw [e]
            exact CubePoints.abs_lt _ _ _ _
        have hconst : ∀ y, select g i.castSucc y = select g i.castSucc 0 := fun y ↦ by
          by_contra hne
          refine hi fun v ↦ ?_
          have hlen : (HigherCat.cellIndex (k + 1) (k + 1) i.castSucc).len = 1 :=
            len_cellTop i.castSucc
          have hv := v.isLt
          have hy := (select g i.castSucc y).isLt
          have h0 := (select g i.castSucc 0).isLt
          have hne' := Fin.val_ne_of_ne hne
          by_cases hv0 : (v : ℕ) = select g i.castSucc 0
          exacts [⟨0, Fin.ext hv0.symm⟩, ⟨y, Fin.ext (by
            change (select g i.castSucc y : ℕ) = v; omega)⟩]
        obtain ⟨h₁, h₂⟩ := hbox i
        change (standardIntervals 1 _).a (select g i.castSucc 0) x.2.2 < _ at h₁
        change _ < (standardIntervals 1 _).b (select g i.castSucc (Fin.last _)) x.2.2 at h₂
        rw [hconst] at h₂
        exact not_mem_standardIntervals _ x.2.2 habs ⟨h₁.le, h₂.le⟩
      refine LabelledSimplex.ext_label (PBordSimplex.ext ?_ (Set.ext fun x ↦
        iff_of_false (empty x) fun hx ↦ ?_)) fun q hq _ ↦ (empty _ hq).elim
      · change (fun j ↦ ((outerPoints _ _ _ _).I j).reindex _) = _
        rw [outerPoints_I]
        rfl
      · obtain ⟨⟨p, e⟩, -, -⟩ := (mem_endsConfiguration_M _ _ _ _ _).1 hx
        exact not_mem_box_halfPair _ _ b g i hi (mem_sections.1 p.2 x.2.2).1
          (mem_sections.1 p.2 x.2.2).2
    · have ht := (exists_time_of_mem_halfOverlap hz).resolve_left hsp
      have e : timeSelect (g ≫ halfSelection k b) 0 =
          longTime b (select g (Fin.last k) 0) := by
        refine Fin.ext ?_
        change ((g (Fin.last k)).toOrderHom 0 : ℕ) + halfShift k b (Fin.last k) = _
        cases b <;> simp [longTime, halfShift] <;> rfl
      rw [e]
      exact endsConfiguration_selectedHalf b _ ht (fun i ↦ by_contra fun hi ↦ hsp ⟨i, hi⟩) _
  · refine IntSimplex.ext ?_ ?_ <;>
    · funext j s
      have h : ((timeSelect (g ≫ halfSelection k b) j : Fin 3) : ℕ) =
          (select g (Fin.last k) j : ℕ) + if b then 0 else 1 := by
        change ((g (Fin.last k)).toOrderHom j : ℕ) + halfShift k b (Fin.last k) = _
        cases b <;> simp [halfShift] <;> rfl
      have he : edgeTime L.unop (SimplexCategory.const L.unop ⦋1⦌ (halfEdge b)) s.1 =
          ((if b then 0 else 1 : ℕ) : ℝ) := by
        rw [edgeTime_const]
        cases b <;> rfl
      change 4 * ((timeSelect (g ≫ halfSelection k b) j : Fin 3) : ℝ) - _ =
        4 * ((select g (Fin.last k) j : ℕ) : ℝ) - _ +
          4 * edgeTime L.unop (SimplexCategory.const L.unop ⦋1⦌ (halfEdge b)) s.1
      rw [h, he]
      push_cast
      ring

end TangleGeneral.DimensionOne
