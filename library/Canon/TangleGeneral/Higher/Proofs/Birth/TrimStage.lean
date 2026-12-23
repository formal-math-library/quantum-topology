import Canon.TangleGeneral.Excision.Proofs.Margins.Parameters
import Canon.TangleGeneral.Generation.Proofs.StepLocal.SmoothTrim
import Canon.TangleGeneral.Higher.Proofs.Birth.Chain
import Canon.TangleGeneral.Higher.Proofs.Birth.FoldSet
import Canon.TangleGeneral.Higher.Proofs.Birth.FormMargin
import Canon.TangleGeneral.Higher.Proofs.Birth.LegChoices
import Canon.TangleGeneral.Higher.Proofs.Birth.SmoothMember
import Canon.TangleGeneral.Higher.Proofs.Birth.SqueezeKeep
import Canon.TangleGeneral.Higher.Proofs.Birth.StepClass
import Canon.TangleGeneral.Higher.Proofs.Morse.Squeeze.Trim
import Canon.TangleGeneral.Labels.Proofs.LabelMargin

/-!
# Trimming to the forms of births

The members of a formed tangle have the form of a birth only after some trimming.  The rates after
which they have it are open in the parameters and, with a rate, contain the smaller ones, so they
are chosen smoothly and naturally.  Trimming by the chosen rates, used more and more, deforms a
part of formed tangles which trimmings keep to one whose members all have the form, hence aligned
birth charts with data along the axis.  Horizontal points of the last time lie in every trimmed
box, so the new points stay.

## Main definitions

* `TangleGeneral.Higher.trimTangle σ r`: a tangle trimmed by a smooth rate.
* `TangleGeneral.Higher.formRates`: the rates below one after which the form holds.
* `TangleGeneral.Higher.trimStage`: the deformation.

## Main results

* `TangleGeneral.Higher.simplexMembers_trimTangle`: it is trimmed member by member.
* `TangleGeneral.Higher.hasBirthForm_trimmedAt_one`, `hasMemberCharts_of_hasBirthForm`: the forms.
* `TangleGeneral.Higher.isPoint_trimTangle_iff`: the new points stay.
-/

open CategoryTheory Opposite Set Canon.Bordism HigherBord HigherTangle CobordismGeneral
open TangleGeneral.Continuous
open TangleGeneral.Excision (CutModel trimLo trimHi trimLo_trimLo trimHi_trimHi le_trimLo trimHi_le
  trimLo_lt_trimHi)
open TangleGeneral.Labels (LabelledSimplex pathStart labelModel regridLabels union_eq_part)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

section Trim

variable {k n l m : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k n)}
  {K : Fin (k + n) → ℕ}
  (σ : LabelledSimplex (r := 0) (e := k) (n := n) (pathStart π) K l)
  (r : ExtSimplex l → ℝ) (hr : ExtSimplex.IsSmooth r) (hr' : ∀ s, r s ∈ Ioc (0 : ℝ) 1)

/-- The intervals shrunk about their middles by a rate. -/
def rateTimes {d : ℕ} {K : Fin d → ℕ} (I : ∀ i, IntSimplex (K i) l) : ∀ i, IntSimplex (K i) l :=
  trimTimes I (fun s ↦ r s / 2) (hr.comp_contDiff (φ := fun x ↦ x / 2) (by fun_prop))
    (fun s ↦ half_pos (hr' s).1) fun s ↦ by linarith [(hr' s).2]

/-- Their ends are those shrunk by the rate. -/
theorem rateTimes_eq {d : ℕ} {K : Fin d → ℕ} (I : ∀ i, IntSimplex (K i) l) (i : Fin d)
    (j : Fin (K i + 1)) (s : ExtSimplex l) :
    (rateTimes r hr hr' I i).a j s =
        trimLo (r s) (fun i j ↦ (I i).a j s) (fun i j ↦ (I i).b j s) i j ∧
      (rateTimes r hr hr' I i).b j s =
        trimHi (r s) (fun i j ↦ (I i).a j s) (fun i j ↦ (I i).b j s) i j := by
  constructor <;> simp only [rateTimes, trimTimes, trimLo, trimHi] <;> ring

/-- **The trimmed tangle**: the intervals shrunk by the rate and the members cut down. -/
def trimTangle : LabelledSimplex (r := 0) (e := k) (n := n) (pathStart π) K l :=
  σ.cutDown (rateTimes r hr hr' σ.I) (boxFamily_trimTimes_subset σ.I _ _ _ _)
    fun i j x hx _ h₁ h₂ ↦ σ.cut_submersive i j x hx
      ((trimTimes_mem_Icc σ.I _ _ _ _ i j x.2.2).1.1.trans h₁)
      (h₂.trans (trimTimes_mem_Icc σ.I _ _ _ _ i j x.2.2).2.2)

/-- **It is trimmed member by member.** -/
theorem simplexMembers_trimTangle (s : ExtSimplex l) :
    simplexMembers (trimTangle σ r hr hr') s =
      (labelModel π).trimMember (r s) (simplexMembers σ s) := by
  refine (Generation.simplexMembers_cutDown σ _ _ _ s).trans ?_
  show regridLabels _ _ _ = regridLabels _ _ _
  congr 1 <;> funext i j
  exacts [(rateTimes_eq r hr hr' σ.I i j s).1, (rateTimes_eq r hr hr' σ.I i j s).2]

/-- Equal rates trim alike. -/
theorem trimTangle_congr {r₀ : ExtSimplex l → ℝ} {hr₀ : ExtSimplex.IsSmooth r₀}
    {hr₀' : ∀ s, r₀ s ∈ Ioc (0 : ℝ) 1} {σ₀ : LabelledSimplex (r := 0) (pathStart π) K l}
    (hσ : σ = σ₀) (h : r = r₀) : trimTangle σ r hr hr' = trimTangle σ₀ r₀ hr₀ hr₀' := by
  subst hσ h
  rfl

/-- **Trimming commutes with maps of vertices.** -/
theorem trimTangle_spatial (f : Fin (m + 1) → Fin (l + 1)) :
    (trimTangle σ r hr hr').spatial f =
      trimTangle (σ.spatial f) (r ∘ ExtSimplex.map f) (hr.comp_map f) fun _ ↦ hr' _ := by
  refine simplexMembers_injective ?_
  rw [simplexMembers_spatial]
  funext s
  simp only [Function.comp_apply, simplexMembers_trimTangle, simplexMembers_spatial]
  rfl

/-- The rate one changes nothing. -/
theorem trimTangle_of_forall_eq_one (h : ∀ s, r s = 1) : trimTangle σ r hr hr' = σ := by
  refine simplexMembers_injective (funext fun s ↦ ?_)
  rw [simplexMembers_trimTangle, h s]
  refine Eq.trans ?_ ((labelModel π).regrid_self (isTangFamily_simplexMembers σ) s)
  show regridLabels _ _ _ = regridLabels _ _ _
  congr 1 <;> funext i j <;> simp [trimLo, trimHi]

end Trim

section Keep

variable {k n : ℕ} {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {G₀ : MarkCondition k (n + 1) V}
  {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  (z : ((markedTangles π V).obj d).obj L) (r : ExtSimplex L.unop.len → ℝ)
  (hr : ExtSimplex.IsSmooth r) (hr' : ∀ s, r s ∈ Ioc (0 : ℝ) 1)

/-- **Trimming keeps the new points**: horizontal points of the last time lie in every trimmed
box. -/
theorem isPoint_trimTangle_iff (y : Fin (k + (n + 1)) → ℝ) (s : ExtSimplex L.unop.len) :
    (newMarking π G₀).IsPoint (K := d) (L := L)
        (trimTangle (z : LabelledSimplex (r := 0) (pathStart (markProj π V))
          (fun i ↦ (d.unop i).len) L.unop.len) r hr hr') y s ↔
      (newMarking π G₀).IsPoint z y s :=
  let σ : LabelledSimplex (r := 0) (pathStart (markProj π V)) (fun i ↦ (d.unop i).len)
    L.unop.len := z
  isPoint_cutDown_iff z (rateTimes r hr hr' σ.I) (boxFamily_trimTimes_subset σ.I _ _ _ _)
    (fun i j x hx _ h₁ h₂ ↦ σ.cut_submersive i j x hx
      ((trimTimes_mem_Icc σ.I _ _ _ _ i j x.2.2).1.1.trans h₁)
      (h₂.trans (trimTimes_mem_Icc σ.I _ _ _ _ i j x.2.2).2.2))
    (fun _ _ hp ↦ mem_boxFamily_trimTimes_of_horizontal (d := k + n) σ.toPBordSimplex _ _ _ _
      hp.1 hp.2) y s

end Keep

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {p : Fin (n + 1)} {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}

/-- A member with the form after some trimming has it after more trimming. -/
theorem hasBirthForm_trimMember_of_le {K : Fin (k + (n + 1)) → ℕ}
    {μ : TangMember (markProj π (Mark k n)) K} {c c' : ℝ} (hle : c ≤ c')
    (hlt : ∀ i j, μ.base.lo i j ≤ μ.base.hi i j)
    (h : HasBirthForm p Q ((labelModel (markProj π (Mark k n))).trimMember c' μ)) :
    HasBirthForm p Q ((labelModel (markProj π (Mark k n))).trimMember c μ) := by
  have e := (labelModel (markProj π (Mark k n))).regrid_regrid (lo := trimLo c' μ.base.lo μ.base.hi)
    (hi := trimHi c' μ.base.lo μ.base.hi) (lo' := trimLo c μ.base.lo μ.base.hi)
    (hi' := trimHi c μ.base.lo μ.base.hi) μ fun i ↦
      ⟨by simp only [trimLo]; nlinarith [hlt i 0],
        by simp only [trimHi]; nlinarith [hlt i (Fin.last _)]⟩
  exact Eq.subst (motive := HasBirthForm p Q) e (h.regrid _ _)

/-- The intervals of the members of a tangle are not empty. -/
theorem lo_le_hi_simplexMembers {l : ℕ} {K : Fin (k + (n + 1)) → ℕ}
    (σ : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n))) K l) (s : ExtSimplex l)
    (i : Fin (k + (n + 1))) (j : Fin (K i + 1)) :
    (simplexMembers σ s).base.lo i j ≤ (simplexMembers σ s).base.hi i j :=
  ((σ.I i).lt j s).le

/-- A member of a tangle with the form has an aligned birth chart. -/
theorem exists_isBirthChart_member {l : ℕ} {K : Fin (k + (n + 1)) → ℕ}
    (σ : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n))) K l) {s : ExtSimplex l}
    (h : HasBirthForm p Q (simplexMembers σ s)) :
    ∃ dom φ F sh, IsBirthChart p (memberOverPoint σ.toPBordSimplex.M s) dom φ F sh := by
  obtain ⟨N, dom, φ, F, sh, -, -, -, -, hc⟩ := exists_isBirthChart_of_hasBirthForm h
    (M := σ.toPBordSimplex.M) (s := s) (W₀ := univ) fun e ↦ by
      rw [← union_eq_part, show e ∈ (simplexMembers σ s).base.union ↔ _ from mem_union_stableTuple]
      refine and_congr_right fun _ ↦ ?_
      rw [show ((0 : Fin 0 → ℝ), e.2, s) =
        ((fun i ↦ toEuclid (k + (n + 1)) e (Sum.inl i),
          fun j ↦ toEuclid (k + (n + 1)) e (Sum.inr j), s) : Total 0 (k + (n + 1)) l) from
        Prod.ext (Subsingleton.elim _ _) rfl, and_iff_left (mem_univ _)]
      exact Iff.rfl
  exact ⟨_, _, _, _, by simpa using hc⟩

/-- **Members with the form have aligned birth charts.** -/
theorem hasMemberCharts_of_hasBirthForm {l : ℕ} {K : Fin (k + (n + 1)) → ℕ}
    (σ : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n))) K l)
    (h : ∀ s, HasBirthForm p Q (simplexMembers σ s)) :
    HasMemberCharts σ.toPBordSimplex p := fun s ↦
  exists_isBirthChart_member σ (h s)

section Rates

variable {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((markedTangles π (Mark k n)).obj d).Subcomplex}
  (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1)) (hQ : IsOpenCondition Q)
  (hZ : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) (s : ExtSimplex L.unop.len),
    HasBirthFormNear p Q (simplexMembers (z.1 : LabelledSimplex (r := 0)
      (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len) L.unop.len) s))

/-- **The rates to the forms**: below some rate, less than one, after which the member has the
form. -/
def formRates : SmoothMargins (Z : SSet) ℝ where
  Allows L z s c := 0 < c ∧ ∃ c' ∈ Ioo c 1, HasBirthForm p Q
    ((labelModel (markProj π (Mark k n))).trimMember c' (simplexMembers (z.1 : LabelledSimplex
      (r := 0) (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len) L.unop.len) s))
  map_iff L L' f z s c := by
    show (_ ∧ ∃ c' ∈ _, HasBirthForm p Q (_ : TangMember _ _)) ↔ _
    rw [show simplexMembers ((Z : SSet).map f z).1 s = _ from
      congrFun (simplexMembers_spatial f.unop.toOrderHom (z.1 : LabelledSimplex (r := 0)
        (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len) L.unop.len)) s]
    rfl
  isOpen L z := by
    have : LocallyPathConnectedSpace (ExtSimplex L.unop.len) :=
      (ExtSimplex.chart L.unop.len).isOpenEmbedding.locallyPathConnectedSpace
    let σ : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
      (fun i ↦ (d.unop i).len) L.unop.len := z.1
    let Pr : ℝ → ExtSimplex L.unop.len → Prop := fun c' s ↦ HasBirthForm p Q
      ((labelModel (markProj π (Mark k n))).trimMember c' (simplexMembers σ s))
    refine isOpen_iff_forall_mem_open.2 fun ⟨s, c⟩ ⟨hc, c', hc', h⟩ ↦ ?_
    obtain ⟨c₁, hcc₁, hc₁⟩ := exists_between hc'.1
    have hS := CutModel.HasBoxMargin.isOpen_exists_trimMember
      (hasBoxMargin_labelModel_hasBirthForm (p := p) hπ hQ) (v := simplexMembers σ)
      (isTangFamily_simplexMembers σ) (hc.trans hcc₁).le
    refine ⟨{t | ∃ e ∈ Ioo c₁ 1, Pr e t} ×ˢ Ioo 0 c₁, ?_, hS.prod isOpen_Ioo,
      ⟨c', ⟨hc₁, hc'.2⟩, h⟩, hc, hcc₁⟩
    rintro ⟨t, e⟩ ⟨⟨e', he', ht⟩, he⟩
    exact ⟨he.1, e', ⟨he.2.trans he'.1, he'.2⟩, ht⟩
  convex L z s := OrdConnected.convex ⟨fun _ ha _ hb _ hc ↦
    ⟨ha.1.trans_le hc.1, hb.2.imp fun _ h ↦ ⟨⟨hc.2.trans_lt h.1.1, h.1.2⟩, h.2⟩⟩⟩
  exists_allows L z s := by
    obtain ⟨-, c, hc, h⟩ := hZ z s
    refine ⟨c / 4, by linarith [hc.1], c / 2, ⟨by linarith [hc.1], by linarith [hc.2]⟩, ?_⟩
    exact hasBirthForm_trimMember_of_le (by linarith [hc.1]) (lo_le_hi_simplexMembers _ s) h

/-- The chosen rates are rates. -/
theorem choice_formRates_mem {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L)
    (s : ExtSimplex L.unop.len) : (formRates hπ hQ hZ).choice z s ∈ Ioc (0 : ℝ) 1 :=
  ⟨((formRates hπ hQ hZ).allows_choice z s).1,
    let ⟨_, hc, _⟩ := ((formRates hπ hQ hZ).allows_choice z s).2
    (hc.1.trans hc.2).le⟩

/-- A tangle of the part trimmed by its rates at times at the vertices. -/
def trimmedAt {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L) :
    LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len)
      L.unop.len :=
  trimTangle z.1 (rampRate w ((formRates hπ hQ hZ).choice z))
    (isSmooth_rampRate w ((formRates hπ hQ hZ).isSmooth_choice z))
    fun s ↦ rampRate_mem w (choice_formRates_mem hπ hQ hZ z s)

/-- At the times zero nothing is trimmed. -/
theorem trimmedAt_zero {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) :
    trimmedAt hπ hQ hZ (fun _ ↦ 0) z = z.1 :=
  trimTangle_of_forall_eq_one _ _ _ _ fun s ↦ rampRate_zero _ s

/-- Trimming at times commutes with maps of vertices. -/
theorem trimmedAt_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L) :
    trimmedAt hπ hQ hZ (w ∘ f.unop.toOrderHom) ((Z : SSet).map f z) =
      (trimmedAt hπ hQ hZ w z).spatial f.unop.toOrderHom := by
  refine Eq.trans (trimTangle_congr _ _ _ _ rfl ?_)
    (trimTangle_spatial z.1 _ _ _ f.unop.toOrderHom).symm
  funext s
  rw [Function.comp_apply, rampRate_map]
  exact congrArg (rampRate _ · s) (funext fun t ↦ (formRates hπ hQ hZ).choice_map f z t)

/-- **At the end every member has the form.** -/
theorem hasBirthForm_trimmedAt_one {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L)
    (s : ExtSimplex L.unop.len) :
    HasBirthForm p Q (simplexMembers (trimmedAt hπ hQ hZ (fun _ ↦ 1) z) s) := by
  obtain ⟨-, c, hc, h⟩ := (formRates hπ hQ hZ).allows_choice z s
  refine Eq.subst (motive := HasBirthForm p Q) (simplexMembers_trimTangle _ _ _ _ s).symm ?_
  exact hasBirthForm_trimMember_of_le ((rampRate_one _ s).trans_le hc.1.le)
    (lo_le_hi_simplexMembers _ s) h

variable (S : SimplexData (Z : SSet))
  (hmem : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L),
    trimmedAt hπ hQ hZ w z ∈ Z.obj L)

/-- **The trimming as a deformation** of data of a part which it keeps. -/
def trimStage : S.Stage where
  deform w D := S.choose ⟨_, hmem w (S.toSimplex D)⟩
  congr w _ _ h := by rw [h]
  natural f w D :=
    ((S.toSimplex_choose _).trans (Subtype.ext ((congrArg (trimmedAt hπ hQ hZ _)
      (S.toSimplex_comap f D)).trans (trimmedAt_map hπ hQ hZ f w _)))).trans
        (congrArg ((Z : SSet).map f) (S.toSimplex_choose _).symm)

/-- **Its values are the trimmed tangles.** -/
theorem toSimplex_trimStage {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (D : S.Data L) :
    (S.toSimplex ((trimStage hπ hQ hZ S hmem).deform w D)).1 =
      trimmedAt hπ hQ hZ w (S.toSimplex D) :=
  congrArg Subtype.val (S.toSimplex_choose _)

end Rates

/-- **Trimming keeps the form near the centred box.** -/
theorem hasBirthFormNear_trimTangle {l : ℕ} {K : Fin (k + (n + 1)) → ℕ}
    (σ : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n))) K l)
    (r : ExtSimplex l → ℝ) (hr : ExtSimplex.IsSmooth r) (hr' : ∀ s, r s ∈ Ioc (0 : ℝ) 1)
    (s : ExtSimplex l) (h : HasBirthFormNear p Q (simplexMembers σ s)) :
    HasBirthFormNear p Q (simplexMembers (trimTangle σ r hr hr') s) := by
  obtain ⟨c, hc, hf⟩ := (hasBirthFormNear_simplexMembers_iff σ s).1 h
  refine (hasBirthFormNear_simplexMembers_iff _ s).2 ⟨c, hc, ?_⟩
  have hlt := lo_le_hi_simplexMembers σ s
  rw [simplexMembers_trimTangle]
  have hle : r s * c ≤ c := mul_le_of_le_one_left hc.1.le (hr' s).2
  refine Eq.subst (motive := HasBirthForm p Q) ?_ (hasBirthForm_trimMember_of_le hle hlt hf)
  refine (((labelModel (markProj π (Mark k n))).regrid_regrid _ fun i ↦
    ⟨le_trimLo hc.2 (trimLo_lt_trimHi (hr' s).1 ((σ.I i).lt 0 s)).le,
      trimHi_le hc.2 (trimLo_lt_trimHi (hr' s).1 ((σ.I i).lt _ s)).le⟩).trans ?_).symm
  show regridLabels _ _ _ = regridLabels _ _ _
  rw [← trimLo_trimLo, ← trimHi_trimHi]

end TangleGeneral.Higher
