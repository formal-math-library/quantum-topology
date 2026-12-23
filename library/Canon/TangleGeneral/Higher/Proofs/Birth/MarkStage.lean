import Canon.TangleGeneral.Higher.Proofs.Birth.AlongKeep
import Canon.TangleGeneral.Higher.Proofs.Birth.AlongMem
import Canon.TangleGeneral.Higher.Proofs.Birth.MarkMove

/-!
# Moving the marks at the end of the contraction along the axis

At the end of the contraction along the axis the members follow one source point at each
parameter.  So moving the marks of the sources straight to given ones deforms the contracted
families further: the members stay, and the data stay in the class of births where the second
derivatives of the profiles are allowed along the segments of marks at the centres.

## Main definitions

* `TangleGeneral.Higher.movedImage`: the contracted families with moved sources.
* `TangleGeneral.Higher.markStage`: **the deformation.**

## Main results

* `TangleGeneral.Higher.IsBirthChart.hasAxisValueAt_member`: allowed marks in charts of members.
* `TangleGeneral.Higher.movedImage_zero`: it starts at the end of the contraction.
* `TangleGeneral.Higher.hasBirthFormNear_movedImage`: **the form is kept.**
* `TangleGeneral.Higher.movedImage_mem_birthPart_inf_newPart`: **the part and its new middle.**
-/

open CategoryTheory Opposite Set Function HigherBord HigherTangle CobordismGeneral
open CobordismGeneral.Generation (Coord)
open TangleGeneral.Labels (LabelledSimplex pathStart points Labelled)
open TangleGeneral.Continuous
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)} {K : Fin (k + (n + 1)) → ℕ}
  {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}

/-- **The allowed marks are allowed in the charts of the members.** -/
theorem IsBirthChart.hasAxisValueAt_member {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l}
    {s : ExtSimplex l} {D : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
    {ψ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
    {G : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sg : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
    (g : IsBirthChart (l := 0) p (memberOverPoint σ.M s) D ψ G sg) (hn : 1 ≤ n)
    (hc : HasMemberCharts σ p) {X c : ℝ} {μ : Mark k n} (hX : (Pi.single p X, pointParam) ∈ D)
    (h : (((s, X), c), μ) ∈ markValueSet p Q σ) :
    HasAxisValueAt p Q μ (sheetVelocity ψ (Pi.single p X, pointParam))
      (fun u ↦ G (u, pointParam)) X c := by
  obtain ⟨V, dom, φ, F, sh, -, hch, hx, -, hv, hF⟩ := exists_chart_near_single (σ := σ)
    (W₀ := univ) isOpen_univ (by simpa using g) hX
  have := hasAxisValueAt_of_mem_markValueSet hn hc h hch inter_subset_left hx
  rwa [hv, hF] at this

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1)
    (pathStart (markProj π (Mark k n)))).obj d).Subcomplex}
  (S : SimplexData (Z : SSet))
  (r : (Z : SSet) ⟶ (Labelled (r := 0) (e := k) (n := n + 1)
    (pathStart (markProj π (Mark k n)))).obj d)
  (α : TwistAction k (n + 1) (Mark k n)) (hn : 1 ≤ n)
  (J : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L →
    ∀ i, IntSimplex (d.unop i).len L.unop.len)
  (hJ : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L),
    J ((Z : SSet).map f z) = fun i ↦ (J z i).spatial f.unop.toOrderHom)
  (ζ : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → (Fin (L.unop.len + 1) → ℝ) → ℝ)
  (hζ : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L), ContDiff ℝ ∞ (ζ z))
  (hζn : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L)
    (s : ExtSimplex L'.unop.len),
    ζ ((Z : SSet).map f z) s.1 = ζ z (ExtSimplex.pushforward f.unop.toOrderHom s.1))
  (hroom : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    IsAlongRoom p (LabelledSimplex.toPBordSimplex (r.app L z)) (J z) (ζ z))
  (hcut : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L),
    AlongCuts p (LabelledSimplex.toPBordSimplex (r.app L z)) (J z) (ζ z) (alongScale w))
  (b : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → C(ExtSimplex L.unop.len, Mark k n))
  (hb : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L)
    (s : ExtSimplex L'.unop.len),
    b ((Z : SSet).map f z) s = b z (ExtSimplex.map f.unop.toOrderHom s))

/-- **A family contracted to the end with the marks of its source moved** at the times at the
vertices. -/
def movedImage {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L) :
    LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n)))
      (fun i ↦ (d.unop i).len) L.unop.len :=
  alongLabelled (σ := moveSource (b z) w (r.app L z)) α hn (hroom z) (hζ z)
    (contDiff_alongScale fun _ ↦ 1).1 (fun s ↦ (alongScale_mem (fun _ ↦ 1) s).1)
    (contDiff_alongScale fun _ ↦ 1).2 (fun s ↦ (alongScale_mem (fun _ ↦ 1) s).2)
    (alongScale_eq_one_or_alongFactor_eq_zero fun _ ↦ 1) (hcut (fun _ ↦ 1) z)

/-- **At the time zero it is the end of the contraction.** -/
theorem movedImage_zero {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) :
    movedImage r α hn J ζ hζ hroom hcut b (fun _ ↦ 0) z =
      alongImage r α hn J ζ hζ hroom hcut (fun _ ↦ 1) z :=
  alongLabelled_congr α hn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (moveSource_zero (b z) (r.app L z)) rfl
    (fun _ ↦ rfl) (fun _ ↦ rfl) fun _ ↦ rfl

/-- **At the time one the values are the given marks**, following the shear from the sources. -/
theorem value_movedImage_one {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L)
    (q : points (movedImage r α hn J ζ hζ hroom hcut b (fun _ ↦ 1) z).M) :
    ∃ A, ((movedImage r α hn J ζ hζ hroom hcut b (fun _ ↦ 1) z).label q).1.1.2 =
      α.act A (b z q.1.2) :=
  ⟨_, (congrArg Prod.snd (value_alongLabelled α hn _ _ _ _ _ _ _ _ q)).trans
    (congrArg (α.act _) (value_moveSource_one (b z) _ _))⟩

include hJ hζ hζn hcut in
/-- The cuts of a face are those of the family at the pushed parameters. -/
theorem alongCuts_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L) :
    AlongCuts p ((r.app L z : LabelledSimplex (r := 0) (e := k) (n := n + 1)
      (pathStart (markProj π (Mark k n))) _ _).spatial f.unop.toOrderHom).toPBordSimplex
      (fun i ↦ (J z i).spatial f.unop.toOrderHom)
      (ζ z ∘ ExtSimplex.pushforward f.unop.toOrderHom)
      (alongScale (fun _ ↦ 1) ∘ ExtSimplex.pushforward f.unop.toOrderHom) := by
  have hσ : (r.app L' ((Z : SSet).map f z) : LabelledSimplex (r := 0) (e := k) (n := n + 1)
      (pathStart (markProj π (Mark k n))) _ _) = (r.app L z : LabelledSimplex (r := 0) (e := k)
        (n := n + 1) (pathStart (markProj π (Mark k n))) _ _).spatial f.unop.toOrderHom :=
    ConcreteCategory.congr_hom (r.naturality f) z
  have h := hcut ((fun _ ↦ 1) ∘ f.unop.toOrderHom) ((Z : SSet).map f z)
  rw [hσ, hJ, alongScale_pushforward (fun _ : Fin (L.unop.len + 1) ↦ (1 : ℝ))] at h
  exact h.congr (hζ _) ((hζ z).comp (ExtSimplex.pushforward _).contDiff)
    ((contDiff_alongScale _).1.comp (ExtSimplex.pushforward _).contDiff) (hζn f z)

include hJ hζn hb in
/-- The moved images commute with maps of vertices. -/
theorem movedImage_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L) :
    movedImage r α hn J ζ hζ hroom hcut b (w ∘ f.unop.toOrderHom) ((Z : SSet).map f z) =
      (movedImage r α hn J ζ hζ hroom hcut b w z).spatial f.unop.toOrderHom := by
  have hσ : (r.app L' ((Z : SSet).map f z) : LabelledSimplex (r := 0) (e := k) (n := n + 1)
      (pathStart (markProj π (Mark k n))) _ _) = (r.app L z : LabelledSimplex (r := 0) (e := k)
        (n := n + 1) (pathStart (markProj π (Mark k n))) _ _).spatial f.unop.toOrderHom :=
    ConcreteCategory.congr_hom (r.naturality f) z
  have hT := alongScale_pushforward (fun _ : Fin (L.unop.len + 1) ↦ (1 : ℝ)) f.unop.toOrderHom
  refine Eq.trans ?_ (alongLabelled_spatial (σ := moveSource (b z) w (r.app L z)) α hn (hroom z)
    (hζ z) (contDiff_alongScale fun _ ↦ 1).1 (fun s ↦ (alongScale_mem (fun _ ↦ 1) s).1)
    (contDiff_alongScale fun _ ↦ 1).2 (fun s ↦ (alongScale_mem (fun _ ↦ 1) s).2)
    (alongScale_eq_one_or_alongFactor_eq_zero fun _ ↦ 1) (hcut (fun _ ↦ 1) z)
    f.unop.toOrderHom (alongCuts_map r J hJ ζ hζ hζn hcut f z)).symm
  refine alongLabelled_congr α hn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ (hJ f z) (hζn f z)
    (fun s ↦ congrFun hT s.1)
    fun s ↦ congrFun (alongFactor_pushforward (fun _ ↦ 1) f.unop.toOrderHom) s.1
  rw [hσ]
  exact moveSource_spatial (b z) _ _ w _ (hb f z)

variable (hmem : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L),
  movedImage r α hn J ζ hζ hroom hcut b w z ∈ Z.obj L)

include hJ hζn hb in
/-- **The deformation which moves the marks** of the contracted families. -/
def markStage : S.Stage where
  deform w D := S.choose (⟨_, hmem w (S.toSimplex D)⟩ : (Z : SSet).obj _)
  congr := fun w _ _ h ↦ (S.toSimplex_choose _).trans
    ((Subtype.ext (congrArg (movedImage r α hn J ζ hζ hroom hcut b w) h)).trans
      (S.toSimplex_choose _).symm)
  natural := fun f w D ↦ (S.toSimplex_choose _).trans
    ((Subtype.ext ((congrArg (movedImage r α hn J ζ hζ hroom hcut b _)
        (S.toSimplex_comap f D)).trans
        (movedImage_map r α hn J hJ ζ hζ hζn hroom hcut b hb f w (S.toSimplex D)))).trans
      (congrArg ((Z : SSet).map f) (S.toSimplex_choose _)).symm)

/-- Its values are the moved images. -/
theorem toSimplex_markStage {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (D : S.Data L) :
    (S.toSimplex ((markStage S r α hn J hJ ζ hζ hζn hroom hcut b hb hmem).deform w D)).1 =
      movedImage r α hn J ζ hζ hroom hcut b w (S.toSimplex D) :=
  congrArg Subtype.val (S.toSimplex_choose _)

section Keep

variable {ι : Type*} {A : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {j : ℕ}
  {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L)

/-- **The moved images keep the form of a birth** where the second derivatives of the profiles are
allowed along the segments from the marks at the centres to the given ones. -/
theorem hasBirthFormNear_movedImage (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1))
    {s : ExtSimplex L.unop.len} {D : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
    {ψ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
    {G : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sg : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
    (g : IsBirthChart (l := 0) p
      (memberOverPoint (LabelledSimplex.toPBordSimplex (r.app L z)).M s) D ψ G sg)
    (hc : (Pi.single p (ζ z s.1), pointParam) ∈ D) {μ₀ : ExtSimplex L.unop.len → Mark k n}
    (hμ₀ : ∀ z₀, (simplexMembers (r.app L z) s).label
        ((0 : ℕ → ℝ), ψ (Pi.single p (ζ z s.1), pointParam)) = some z₀ → z₀.1.1.2 = μ₀ s)
    (hdata : ∀ Y, (Pi.single p Y, pointParam) ∈ D →
      Y ∈ Ioo ((J z (axisDir k n)).a 0 s) ((J z (axisDir k n)).b (Fin.last _) s) →
      (s, deriv (deriv (axisRestriction (fun y ↦ G (y, pointParam)) p)) Y) ∈
        segmentValueSet p (IsPairClass A j) (LabelledSimplex.toPBordSimplex (r.app L z))
          (fun t ↦ ζ z t.1) μ₀ (b z)) :
    HasBirthFormNear p (IsPairClass A j)
      (simplexMembers (movedImage r (markTwistAction k n) hn J ζ hζ hroom hcut b w z) s) := by
  refine hasBirthFormNear_alongLabelled (σ := moveSource (b z) w (r.app L z)) g hn (hroom z) (hζ z)
    (contDiff_alongScale fun _ ↦ 1).1 (fun s ↦ (alongScale_mem (fun _ ↦ 1) s).1)
    (contDiff_alongScale fun _ ↦ 1).2 (fun s ↦ (alongScale_mem (fun _ ↦ 1) s).2)
    (alongScale_eq_one_or_alongFactor_eq_zero fun _ ↦ 1) (hcut (fun _ ↦ 1) z) hπ
    fun Y hY hbox z₀ hz₀ a ha ↦ ?_
  have hT : alongScale (fun _ : Fin (L.unop.len + 1) ↦ (1 : ℝ)) s.1 = 0 := alongScale_one s
  simp only [hT, zero_smul, add_zero] at hz₀ ⊢
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1
    ((label_simplexMembers_changeValues (lineValues (b z) w) (r.app L z) s _).symm.trans hz₀)
  show HasAxisValueAt p _ (lineMark u.1.1.2 (b z s) (ExtSimplex.stepTime w s)) _ _ _ a
  rw [hμ₀ u hu]
  refine g.hasAxisValueAt_member hn (hroom z).hasMemberCharts hc
    (mem_markValueSet_of_mem_segmentValueSet (hdata Y hY.1 ?_) ha)
  have := mem_Ioo.2 (hbox (axisDir k n))
  dsimp only at this
  rw [g.alongPoint_axisDir hn (q := (Pi.single p Y, pointParam)) (by simpa using hY)] at this
  simpa using this

variable {B : Sub (markedTangles π (Mark k n))}
  (hB : memberwiseSub (HasBirthFormNear p Q) (fun g _ h ↦ h.restrict g) ≤ B)
  (hbox : ChordKeepsBox (LabelledSimplex.toPBordSimplex (r.app L z)) (J z) (ζ z)
    (alongScale fun _ ↦ 1))
  {τ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n)))
    (fun i ↦ (d.unop i).len) L.unop.len}
  (hI : τ.I = J z)
  (hM : τ.M = (LabelledSimplex.toPBordSimplex (r.app L z)).M ∩ Prod.snd ⁻¹' boxFamily (J z))
  (hform : ∀ s, HasBirthFormNear p Q
    (simplexMembers (movedImage r α hn J ζ hζ hroom hcut b w z) s))
include hB hbox hI hM hform

/-- **The moved images stay in the part at the births and its new middle.** -/
theorem movedImage_mem_birthPart_inf_newPart
    {P : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
      ((markedTangles π (Mark k n)).obj K).obj L → Prop}
    {hP : (newMarking π (filtrationCondition k n ((p : ℕ) + 1))).IsCentreCondition P}
    (h : IsCentredStep (newMarking π (filtrationCondition k n ((p : ℕ) + 1)))
      (oneNewSub π (middleCondition k n ((p : ℕ) + 1)) hP))
    (hBP : ∀ {d L} (z : ((markedTangles π (Mark k n)).obj d).obj L), B.Mem z → P z)
    (hall : B ≤ markedSub (filtrationCondition k n ((p : ℕ) + 2)) π)
    (hτ : τ ∈ (birthPart π p Q B IsStarMember d ⊓ newPart h.mem_of_simplicial d).obj L) :
    movedImage r α hn J ζ hζ hroom hcut b w z ∈
      (birthPart π p Q B IsStarMember d ⊓ newPart h.mem_of_simplicial d).obj L :=
  have hT := fun s : ExtSimplex L.unop.len ↦ (alongScale_mem (fun _ ↦ 1) s).1
  have hμ : movedImage r α hn J ζ hζ hroom hcut b w z ∈
      (birthPart π p Q B IsStarMember d).obj L :=
    ⟨⟨hform, hB (K := d) (l := L) _ hform⟩, fun s ↦
      (isStarMember_alongSet_iff hn (hroom z) hT hbox rfl rfl hI hM s).2 (hτ.1.2 s)⟩
  ⟨hμ, mem_newPart_of_alongSet h hn hBP hall (hroom z) hT hbox rfl rfl hI hM hμ hτ.1 hτ.2⟩

end Keep

end TangleGeneral.Higher

end
