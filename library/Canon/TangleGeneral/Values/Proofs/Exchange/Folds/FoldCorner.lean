import Canon.TangleGeneral.Values.Proofs.Exchange.Folds.FoldBirths
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.CornerPoint
import Canon.TangleGeneral.Values.Proofs.Exchange.Planes.BirthCorners

/-!
# The births of the exchange have one corner

Centred at its bottom the curve of the pair is `u ^ 2 (1 + 8 e u)` below the value `- 1 / 432`,
with `e = 1` at both ends.  When `e` falls to zero the birth and, reflected, the mirrored birth
read on the corner inside it come to the parabola over symmetric rows at the tilt `- 1 / 2`,
through models on the corner.

## Main definitions

* `TangleGeneral.Values.capRows`, `shiftedRows`, `capSegment`: the moving intervals.
* `TangleGeneral.Values.capCurve σ e`: the moving curve.

## Main results

* `TangleGeneral.Values.π₀_mk_shiftedCorner_foldMirroredBirth`: **the two have one corner.**
-/

open CategoryTheory Simplicial Opposite Set
open CobordismGeneral.Generation (Strips)
open CobordismGeneral.Values (consIndex mirrorRegion shiftVertices)
open CobordismLow.DimensionTwo.DualPart (cellIndex)
open CobordismLow.Local (pairIndex pairRegion pairCorner)
open Canon (mapSpace)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Values

variable {Z : Local.Diagram 3} {τ : ModelTheory Z} {σ e x : ℝ}

/-- Models on the mirrored configuration, read on the corner inside it, equal those on the corner
with which they agree over the faces. -/
theorem IsShapeModel.shiftedCorner_comp_memberMap_faces
    {Φ : (Fin 2 → SimplexCategory) ⥤ (Fin 3 → SimplexCategory)} {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : SolidGrid E (Φ.obj pairIndex)} {q : (Fin 2 → ℝ) × E → ℝ}
    (h : IsShapeModel τ Φ mirrorRegion G q)
    {G' : SolidGrid F (Φ.obj pairIndex)} {q' : (Fin 2 → ℝ) × F → ℝ}
    (h' : IsShapeModel τ Φ pairCorner G' q') (p : E) (p' : F)
    (hlo : ∀ r y, (G.reindex (Φ.map shiftVertices)).lo r y p = G'.lo r y p')
    (hhi : ∀ r y, (G.reindex (Φ.map shiftVertices)).hi r y p = G'.hi r y p')
    (hq : ∀ z, q (z, p) = q' (z, p')) : shiftedCorner ≫ h.memberMap p = h'.memberMap p' := by
  ext J L x
  obtain ⟨⟨n⟩⟩ := L
  have hs := labelledFace_shiftVertices_comp_mem x.1 x.2
  have e := τ.value_congr_along (h (shiftVertices.op ≫ x.1) hs).1
    (h (shiftVertices.op ≫ x.1) hs).2 (h' x.1 x.2).1 (h' x.1 x.2).2
    (ContinuousAffineMap.const ℝ ℝ p) (ContinuousAffineMap.const ℝ ℝ p')
    (fun r y _ ↦ by simpa [SolidGrid.reindex] using hlo r _)
    (fun r y _ ↦ by simpa [SolidGrid.reindex] using hhi r _)
    (fun z _ ↦ hq z) fun _ : Fin (n + 1) ↦ (0 : ℝ)
  have := congrArg SSet.yonedaEquiv e
  rw [yonedaEquiv_codiscSimplex_comp, yonedaEquiv_codiscSimplex_comp] at this
  exact this

/-- The symmetric rows. -/
def capRows : Strips :=
  .four ![-(1 / 12) - 1 / 512, -(1 / 12) - 1 / 512, -(1 / 32), 1 / 12 - 1 / 512]
    ![-(1 / 12) + 1 / 512, -(1 / 12) + 1 / 512, 1 / 32, 1 / 12 + 1 / 512]
    (fun y ↦ by fin_cases y <;> norm_num)
    (Fin.monotone_iff_le_succ.2 fun y ↦ by fin_cases y <;> simp <;> norm_num)
    (Fin.monotone_iff_le_succ.2 fun y ↦ by fin_cases y <;> simp <;> norm_num)

/-- The rows of the mirrored birth at the cuts of the corner inside it. -/
def shiftedRows : Strips :=
  .four ![-2, -2, -(1 / 16), -(1 / 512)] ![-1, -1, -(1 / 32), 1 / 512]
    (fun y ↦ by fin_cases y <;> norm_num)
    (Fin.monotone_iff_le_succ.2 fun y ↦ by fin_cases y <;> simp <;> norm_num)
    (Fin.monotone_iff_le_succ.2 fun y ↦ by fin_cases y <;> simp <;> norm_num)

/-- The rows move to the symmetric ones. -/
abbrev capSegment (B : Strips) : SolidGrid ℝ ((consIndex (.mk 1) 2).obj pairIndex) :=
  (stripsSolid foldEdge B foldTimes).mix (stripsSolid foldEdge capRows foldTimes)
    Real.smoothTransition Real.smoothTransition.contDiff
    fun p ↦ ⟨Real.smoothTransition.nonneg p, Real.smoothTransition.le_one p⟩

/-- **The centred curve**, in the coordinate with sign `σ` centred at `e / 12`. -/
def capCurve (σ e x : ℝ) : ℝ :=
  -(1 / 432) + (σ * x - e / 12) ^ 2 * (1 + 8 * e * (σ * x - e / 12))

/-- The remaining time. -/
abbrev capTime (p : ℝ) : ℝ :=
  1 - Real.smoothTransition p

/-- Its derivative. -/
theorem deriv_capCurve (σ e x : ℝ) :
    deriv (capCurve σ e) x = σ * (σ * x - e / 12) * (2 + 24 * e * (σ * x - e / 12)) ∧
      deriv (deriv (capCurve σ e)) x = σ ^ 2 * (2 + 48 * e * (σ * x - e / 12)) := by
  have hv : ∀ x, HasDerivAt (fun x ↦ σ * x - e / 12) σ x := fun x ↦
    (((hasDerivAt_id' x).const_mul σ).sub_const (e / 12)).congr_deriv (mul_one σ)
  have h₁ : deriv (capCurve σ e) =
      fun x ↦ σ * (σ * x - e / 12) * (2 + 24 * e * (σ * x - e / 12)) := funext fun x ↦ by
    have h := (((hv x).pow 2).mul (((hv x).const_mul (8 * e)).const_add 1)).const_add
      (-(1 / 432 : ℝ))
    refine (h.congr_deriv ?_).deriv
    simp
    ring
  refine ⟨congrFun h₁ x, ?_⟩
  rw [h₁]
  refine (((((hv x).const_mul σ)).mul (((hv x).const_mul (24 * e)).const_add 2)).congr_deriv
    ?_).deriv
  ring

/-- **Its values**: above the times beside the bottom, below at it, and at a turn either
`- 1 / 432`, with positive curvature, or above. -/
theorem capCurve_values (he : e ∈ Icc (0 : ℝ) 1) {v : ℝ} (hv : σ * x - e / 12 = v) :
    ((-(1 / 12) - 1 / 512 ≤ v ∧ v ≤ -(1 / 12) + 1 / 512 ∨ 1 / 12 - 1 / 512 ≤ v) →
        -(1 / 20000) < capCurve σ e x) ∧
      (-(1 / 32) - e / 48 ≤ v → v ≤ 1 / 32 - 5 * e / 96 → capCurve σ e x < -(1 / 10000)) ∧
      (σ ≠ 0 → deriv (capCurve σ e) x = 0 →
        capCurve σ e x = -(1 / 432) ∧ 0 < deriv (deriv (capCurve σ e)) x ∨ 0 ≤ capCurve σ e x) := by
  obtain ⟨he₀, he₁⟩ := he
  obtain ⟨h₁, h₂⟩ := deriv_capCurve σ e x
  simp only [capCurve, hv] at h₁ h₂ ⊢
  refine ⟨fun h ↦ ?_, fun h h' ↦ ?_, fun hσ hd ↦ ?_⟩
  · rcases h with ⟨h, h'⟩ | h
    · nlinarith [mul_le_mul_of_nonneg_left (show 1 + 8 * v ≤ 1 + 8 * e * v by nlinarith)
        (sq_nonneg v),
        mul_le_mul_of_nonneg_left (show 8 * (v + 1 / 12) - 1 ≥ -(65 / 64) by linarith)
          (sq_nonneg (v + 1 / 12)), sq_le_sq' (show -(1 / 512) ≤ v + 1 / 12 by linarith)
          (show v + 1 / 12 ≤ 1 / 512 by linarith)]
    · nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 1 + 8 * e * v by nlinarith)
        (sq_nonneg v)]
  · rcases le_or_gt (-(9 / 200)) v with h9 | h9
    · have hv2 : v ^ 2 ≤ 81 / 40000 := by nlinarith
      rcases le_or_gt v 0 with h0 | h0
      · nlinarith [mul_le_mul_of_nonneg_left (show 1 + 8 * e * v ≤ 1 by nlinarith) (sq_nonneg v)]
      · have hv3 : v ^ 2 ≤ 1 / 1024 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left
          (show 1 + 8 * e * v ≤ 5 / 4 by nlinarith) (sq_nonneg v)]
    · have hv2 : v ^ 2 ≤ 25 / 9216 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left
        (show 1 + 8 * e * v ≤ 77 / 100 by nlinarith) (sq_nonneg v)]
  · rw [h₁] at hd
    rw [h₂]
    rcases mul_eq_zero.1 hd with hd | hd
    · rw [(mul_eq_zero.1 hd).resolve_left hσ]
      exact Or.inl ⟨by ring, by positivity⟩
    · have hneg : v < 0 := by nlinarith
      have hle : v ≤ -(1 / 12) := by nlinarith
      refine Or.inr ?_
      rw [show 1 + 8 * e * v = 1 / 3 by linarith]
      nlinarith

/-- The moving rows against the centred coordinate. -/
theorem mem_capSegment {B : Strips} (hB : σ = 1 ∧ B = reversedRows ∨ σ = -1 ∧ B = shiftedRows)
    {y : Fin 4} (hy : y ≠ 0) {p : ℝ} (hx : x ∈ (capSegment B).interval 1 y p) :
    ∃ v, σ * x - capTime p / 12 = v ∧ -(1 / 12) - 1 / 512 ≤ v ∧ v ≤ 2 ∧
      (y = 2 → -(1 / 32) - capTime p / 48 ≤ v ∧ v ≤ 1 / 32 - 5 * capTime p / 96) ∧
      (y ≠ 2 → v ≤ -(1 / 12) + 1 / 512 ∨ 1 / 12 - 1 / 512 ≤ v) := by
  have h₀ := Real.smoothTransition.nonneg p
  have h₁ := Real.smoothTransition.le_one p
  refine ⟨_, rfl, ?_⟩
  simp only [SolidGrid.interval, capSegment, SolidGrid.mix, stripsSolid, mem_Icc,
    Matrix.cons_val_one, Matrix.cons_val_zero, capTime] at hx ⊢
  rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases y <;>
    simp [capRows, shiftedRows, reversedRows, Strips.four] at hx hy ⊢
  · exact ⟨by linarith, by linarith, Or.inl (by linarith)⟩
  · exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith, Or.inr (by linarith)⟩
  · exact ⟨by linarith, by linarith, Or.inr (by linarith)⟩
  · exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith, Or.inl (by linarith)⟩

/-- The height of a segment. -/
abbrev capFold (σ : ℝ) : (Fin 2 → ℝ) × ℝ → ℝ :=
  foldHeight (fun p ↦ -((1 + σ * capTime p) / 2)) fun z ↦ capCurve σ (capTime z.2) z.1

/-- **The segments are models on the corner.** -/
theorem isShapeModel_capFold (hτ : τ.AllowsFolds) {B : Strips}
    (hB : σ = 1 ∧ B = reversedRows ∨ σ = -1 ∧ B = shiftedRows) :
    IsShapeModel τ (consIndex (.mk 1) 2) pairCorner (capSegment B) (capFold σ) := by
  intro J f hf
  obtain ⟨a, b, rfl⟩ : ∃ a b : ℕ, J = op (cellIndex a b) :=
    ⟨(J.unop 0).len, (J.unop 1).len,
      Opposite.unop_injective (funext fun i ↦ by fin_cases i <;> rfl)⟩
  obtain ⟨α, β, rfl⟩ : ∃ (α : ⦋a⦌ ⟶ ⦋3⦌) (β : ⦋b⦌ ⟶ ⦋2⦌), f = pairMap α β :=
    ⟨f.unop 0, f.unop 1, Quiver.Hom.unop_inj (funext fun i ↦ by fin_cases i <;> rfl)⟩
  obtain ⟨hα, hβ, hαβ⟩ := pairMap_mem_pairCorner hf
  set G := (capSegment B).reindex ((consIndex (.mk 1) 2).map (pairMap α β).unop)
  have he : ∀ p, capTime p ∈ Icc (0 : ℝ) 1 := fun p ↦
    ⟨sub_nonneg.2 (Real.smoothTransition.le_one p),
      sub_le_self _ (Real.smoothTransition.nonneg p)⟩
  have hσ : σ = 1 ∨ σ = -1 := hB.imp And.left And.left
  have htime : ∀ (c : Fin 3) (p : ℝ), (capSegment B).lo 2 c p = foldTimes.lo c ∧
      (capSegment B).hi 2 c p = foldTimes.hi c := fun c p ↦
    ⟨show (1 - _) * foldTimes.lo c + _ * foldTimes.lo c = _ by ring,
      show (1 - _) * foldTimes.hi c + _ * foldTimes.hi c = _ by ring⟩
  have hspan : ∀ p, G.span 2 p = Ioo (foldTimes.lo (β.toOrderHom 0 : Fin 3))
      (foldTimes.hi (β.toOrderHom (Fin.last _) : Fin 3)) := fun p ↦
    congrArg₂ Ioo (htime _ p).1 (htime _ p).2
  obtain ⟨⟨hlo, -⟩, habove, -⟩ := foldTimes_bounds (β.toOrderHom 0)
  obtain ⟨-, -, -, hbelow, -⟩ := foldTimes_bounds (β.toOrderHom (Fin.last _))
  have hbelow := hbelow (hβ _)
  have hmem : ∀ p, ∀ X ∈ G.span 1 p, ∃ v, σ * X - capTime p / 12 = v ∧
      -(1 / 12) - 1 / 512 ≤ v ∧ v ≤ 2 := fun p X hX ↦ by
    obtain ⟨v₀, e₀, l₀, u₀, -⟩ := mem_capSegment hB (hα 0)
      (left_mem_Icc.2 ((capSegment B).lo_lt_hi 1 (α.toOrderHom 0) p).le)
    obtain ⟨v₁, e₁, l₁, u₁, -⟩ := mem_capSegment hB (hα (Fin.last _))
      (right_mem_Icc.2 ((capSegment B).lo_lt_hi 1 (α.toOrderHom (Fin.last _)) p).le)
    obtain ⟨hX₁, hX₂⟩ : X ∈ Ioo ((capSegment B).lo 1 (α.toOrderHom 0) p)
      ((capSegment B).hi 1 (α.toOrderHom (Fin.last _)) p) := hX
    refine ⟨_, rfl, ?_⟩
    rcases hσ with rfl | rfl <;> constructor <;> linarith
  have hlow : ∀ p, ∀ X ∈ G.span 1 p,
      -(1 / 432) ≤ capCurve σ (capTime p) X ∧ capCurve σ (capTime p) X ≤ 70 := fun p X hX ↦ by
    obtain ⟨v, hv, l, u⟩ := hmem p X hX
    simp only [capCurve, hv]
    obtain ⟨h₀, h₁⟩ := he p
    have h2 : v ^ 2 ≤ 4 := by nlinarith
    constructor
    · nlinarith [mul_nonneg (sq_nonneg v)
        (show 0 ≤ 1 + 8 * capTime p * v by nlinarith)]
    · nlinarith [mul_le_mul_of_nonneg_left
        (show 1 + 8 * capTime p * v ≤ 17 by nlinarith) (sq_nonneg v)]
  have hX2 : ∀ p, ∀ X ∈ G.span 1 p, -(9 / 4) ≤ X ∧ X ≤ 9 / 4 := fun p X hX ↦ by
    obtain ⟨v, hv, l, u⟩ := hmem p X hX
    obtain ⟨h₀, h₁⟩ := he p
    rcases hσ with rfl | rfl <;> constructor <;> linarith
  have hedge : ∀ (y : Fin 2) (p : ℝ), ((capSegment B).lo 0 y p = foldEdge.lo y ∧
      (capSegment B).hi 0 y p = foldEdge.hi y) ∧ -(9 / 2) ≤ foldEdge.lo y ∧ foldEdge.hi y ≤ 4 ∧
      (foldEdge.hi y ≤ -(7 / 2) ∨ 3 ≤ foldEdge.lo y) := fun y p ↦ by
    refine ⟨⟨show (1 - _) * foldEdge.lo y + _ * foldEdge.lo y = _ by ring,
      show (1 - _) * foldEdge.hi y + _ * foldEdge.hi y = _ by ring⟩, ?_⟩
    fin_cases y <;> simp [foldEdge, Strips.two] <;> norm_num
  have htilt : ∀ p, -1 ≤ -((1 + σ * capTime p) / 2) ∧ -((1 + σ * capTime p) / 2) ≤ 0 := fun p ↦ by
    obtain ⟨h₀, h₁⟩ := he p
    rcases hσ with rfl | rfl <;> constructor <;> linarith
  have hm : IsFoldModel G (fun p ↦ -((1 + σ * capTime p) / 2))
      fun z ↦ capCurve σ (capTime z.2) z.1 := by
    refine ⟨by fun_prop, by unfold capCurve; fun_prop, fun p ↦ ⟨?_, ?_⟩, fun p z hz ↦ ?_,
      fun y p z hz hy hI ↦ ?_, fun y p X _ hX hI ↦ ?_, fun y p X hX hd hI ↦ ?_,
      fun p X hX hd hI ↦ ?_⟩
    · exact ((show (-1 : ℝ) ≤ -(1 / 10) by norm_num).trans hlo).trans_eq (htime _ p).1.symm
    · exact (htime _ p).2.trans_le (hbelow.trans (by norm_num))
    · obtain ⟨h₁, h₂⟩ := hlow p _ (hz 1)
      obtain ⟨h₃, h₄⟩ := hX2 p _ (hz 1)
      obtain ⟨t₀, t₁⟩ := htilt p
      obtain ⟨h₅, h₆⟩ : z 0 ∈ Ioo ((capSegment B).lo 0 (0 : Fin 2) p)
        ((capSegment B).hi 0 (Fin.last 1 : Fin 2) p) := hz 0
      obtain ⟨⟨e₀, -⟩, l₀, -⟩ := hedge 0 p
      obtain ⟨⟨-, e₁⟩, -, u₁, -⟩ := hedge (Fin.last 1) p
      have hw : abs (z 0 + -((1 + σ * capTime p) / 2) * z 1) ≤ 15 / 2 :=
        abs_le.2 ⟨by nlinarith, by nlinarith⟩
      simp only [foldHeight]
      refine abs_le.2 ⟨by nlinarith, ?_⟩
      nlinarith [sq_abs (z 0 + -((1 + σ * capTime p) / 2) * z 1),
        pow_le_pow_left₀ (abs_nonneg _) hw 2]
    · have h₁ := (hlow p _ (hz 1)).1
      obtain ⟨h₃, h₄⟩ := hX2 p _ (hz 1)
      obtain ⟨t₀, t₁⟩ := htilt p
      obtain ⟨⟨e₀, e₁⟩, -, -, hs⟩ := hedge y p
      obtain ⟨hy₁, hy₂⟩ : z 0 ∈ Icc ((capSegment B).lo 0 (y : Fin 2) p)
        ((capSegment B).hi 0 (y : Fin 2) p) := hy
      have hw : 1 / 2 ≤ abs (z 0 + -((1 + σ * capTime p) / 2) * z 1) := by
        refine le_abs.2 ?_
        rcases hs with h | h
        · exact Or.inr (by nlinarith)
        · exact Or.inl (by nlinarith)
      rw [hspan] at hI
      have hI' := hI.2
      simp only [foldHeight] at hI'
      nlinarith [sq_abs (z 0 + -((1 + σ * capTime p) / 2) * z 1),
        pow_le_pow_left₀ (by norm_num) hw 2]
    · rw [hspan] at hI
      obtain ⟨hI₀, hI₁⟩ := hI
      obtain ⟨v, hv, l, -, hmid, hside⟩ := mem_capSegment hB (hα y) hX
      by_cases e : α.toOrderHom y = 2
      · have := (capCurve_values (he p) hv).2.1 (hmid e).1 (hmid e).2
        linarith [habove ((hαβ.resolve_left fun h ↦ h y e) 0)]
      · have := (capCurve_values (he p) hv).1 ((hside e).imp_left fun h ↦ ⟨l, h⟩)
        linarith
    · obtain ⟨hI₀, hI₁⟩ : capCurve σ (capTime p) X ∈
        Icc (foldTimes.lo (β.toOrderHom y : Fin 3)) (foldTimes.hi (β.toOrderHom y : Fin 3)) := by
        rw [← (htime _ p).1, ← (htime _ p).2]
        exact hI
      obtain ⟨-, ha, hbot, hb, -⟩ := foldTimes_bounds (β.toOrderHom y)
      rcases (capCurve_values (he p) rfl).2.2 (by rcases hσ with rfl | rfl <;> norm_num) hd
        with ⟨e, -⟩ | e
      · by_cases h0 : β.toOrderHom y = 0
        · linarith [hbot h0]
        · linarith [ha h0]
      · linarith [hb (hβ y)]
    · rcases (capCurve_values (he p) rfl).2.2 (by rcases hσ with rfl | rfl <;> norm_num) hd
        with ⟨-, e⟩ | e
      · exact Or.inl e
      · rw [hspan] at hI
        linarith [hI.2]
  exact ⟨hm.isSolidModel, hm.allowed hτ⟩

/-- **The two births have one corner.** -/
theorem π₀_mk_shiftedCorner_foldMirroredBirth (hτ : τ.AllowsFolds) :
    SSet.π₀.mk (mapSpace.ofHom (shiftedCorner ≫ foldMirroredBirth hτ)) =
      SSet.π₀.mk (regionCorner (mapSpace.ofHom (foldBirth hτ))) := by
  have hb : IsShapeModel τ (consIndex (.mk 1) 2) pairCorner (capSegment reversedRows) (capFold 1) :=
    fun {J} f hf ↦ isShapeModel_capFold hτ (Or.inl ⟨rfl, rfl⟩) f hf
  have hm : IsShapeModel τ (consIndex (.mk 1) 2) pairCorner (capSegment shiftedRows)
      (capFold (-1)) := fun {J} f hf ↦ isShapeModel_capFold hτ (Or.inr ⟨rfl, rfl⟩) f hf
  have hbirth : IsShapeModel τ (consIndex (.mk 1) 2) pairRegion _ _ := fun {J} f hf ↦
    isShapeModel_foldBirth hτ f hf
  have hmirror : IsShapeModel τ (consIndex (.mk 1) 2) mirrorRegion _ _ := fun {J} f hf ↦
    isShapeModel_foldMirroredBirth hτ f hf
  have h₀ := Real.smoothTransition.zero_of_nonpos (le_refl (0 : ℝ))
  have h₁ := Real.smoothTransition.one_of_one_le (le_refl (1 : ℝ))
  have e₀ : shiftedCorner ≫ foldMirroredBirth hτ = hm.memberMap (0 : ℝ) := by
    refine hmirror.shiftedCorner_comp_memberMap_faces hm 0 0 (fun r y ↦ ?_) (fun r y ↦ ?_)
      fun z ↦ ?_
    · fin_cases r <;> fin_cases y <;>
        simp [capSegment, SolidGrid.mix, SolidGrid.reindex, stripsSolid, h₀, foldRows, shiftedRows,
          Strips.four] <;> rfl
    · fin_cases r <;> fin_cases y <;>
        simp [capSegment, SolidGrid.mix, SolidGrid.reindex, stripsSolid, h₀, foldRows, shiftedRows,
          Strips.four] <;> rfl
    · simp [capFold, pairFold, foldHeight, capCurve, pairCurve, capTime, h₀]
      ring
  have e₁ : hm.memberMap (1 : ℝ) = hb.memberMap (1 : ℝ) :=
    hm.memberMap_congr hb 1 1 (fun r y ↦ by simp [capSegment, SolidGrid.mix, h₁])
      (fun r y ↦ by simp [capSegment, SolidGrid.mix, h₁])
      fun z ↦ by simp [capFold, foldHeight, capCurve, capTime, h₁]
  rw [regionCorner_ofHom, e₀, hm.π₀_mk_memberMap 0 1, e₁, hb.π₀_mk_memberMap 1 0]
  refine congrArg (fun v ↦ SSet.π₀.mk (mapSpace.ofHom v)) (hb.memberMap_congr
    (hbirth.mono (CobordismLow.Local.pairCorner_le_old.trans
      (CobordismLow.Local.pairOld_le.trans CobordismLow.Local.pairCell_le))) 0 0
    (fun r y ↦ by simp [capSegment, SolidGrid.mix, h₀])
    (fun r y ↦ by simp [capSegment, SolidGrid.mix, h₀]) fun z ↦ ?_)
  simp [capFold, pairFold, foldHeight, capCurve, pairCurve, capTime, h₀]
  ring

end TangleGeneral.Values

end
