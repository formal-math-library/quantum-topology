import Canon.TangleGeneral.Higher.Proofs.Morse.Squeeze.Margins
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.CentreMark
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.StagedMember

/-!
# The marks at the centres of the families of a slot

The values at the centres of the families of a slot of the step of Morse points are continuous and
natural.  For the aligned slope class over the step of the filtration they are new, so where a
saddle graph lifts to the family their data are Morse points of the index with the slope.

## Main definitions

* `TangleGeneral.Higher.slotMark`: the values at the centres.

## Main results

* `TangleGeneral.Higher.slotMark_map`: they pull back.
* `TangleGeneral.Higher.SaddleGraph.exists_centreData_slotMark`: their data in a saddle graph.
-/

open CategoryTheory Simplicial Opposite Matrix Set Filter Canon.Bordism HigherBord HigherTangle
  CobordismGeneral
open TangleGeneral.Labels (LabelledSimplex PathSpace pathStart baseMap)
open TangleGeneral.Continuous
open TangleGeneral.Generation (OffBoundary)
open scoped ContDiff Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n j : ℕ} {V : Type} [TopologicalSpace V] {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {G G₀ : MarkCondition k (n + 1) V}
  (h₀ : IsGoodOffHorizontal π G₀) (hle : ∀ {U e v}, G₀.Good U e v → G.Good U e v)
  (hj : j ≤ n + 1) {J : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  (t : OffBoundary (HigherCat.cellIndex (k + (n + 1)) (k + (n + 1))) J)

/-- The points over the centres of a family of a slot. -/
def slotCentrePoint {L : SimplexCategoryᵒᵖ} (z : (morseSlot h₀ hle j t).obj L) :
    C(ExtSimplex L.unop.len, Labels.points (morseStepFamily h₀ hle j z.1).toPBordSimplex.M) where
  toFun s := ⟨(euclid 0 (k + (n + 1)) ((0 : Fin 0 → ℝ), morseCentre h₀ hle j z.1 s), s),
    euclid_mem_fibre ((isCentredFamily_morseCentre h₀ hle j z.1 hj).mem s)⟩
  continuous_toFun := (((euclid 0 (k + (n + 1))).continuous.comp (continuous_const.prodMk
    (IsCentredFamily.continuous (d := k + n) (isCentredFamily_morseCentre h₀ hle j z.1 hj)))
      ).prodMk continuous_id).subtype_mk _

/-- **The values at the centres** of a family of a slot. -/
def slotMark {L : SimplexCategoryᵒᵖ} (z : (morseSlot h₀ hle j t).obj L) :
    C(ExtSimplex L.unop.len, V) :=
  (⟨fun x ↦ x.1.1.2, continuous_snd.comp (continuous_fst.comp continuous_subtype_val)⟩ :
      C(PathSpace (markProj π V), V)).comp
    ((morseStepFamily h₀ hle j z.1).label.comp (slotCentrePoint h₀ hle hj t z))

/-- **The values pull back.** -/
theorem slotMark_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (z : (morseSlot h₀ hle j t).obj L) :
    slotMark h₀ hle hj t ((morseSlot h₀ hle j t).map f z) =
      (slotMark h₀ hle hj t z).comp
        ⟨ExtSimplex.map f.unop.toOrderHom, ExtSimplex.continuous_map _⟩ := by
  refine ContinuousMap.ext fun s ↦ ?_
  let σ := morseStepFamily h₀ hle j z.1
  let q := slotCentrePoint h₀ hle hj t ((morseSlot h₀ hle j t).map f z) s
  exact congrArg (fun x : PathSpace (markProj π V) ↦ x.1.1.2)
    (σ.label_congr (q := ⟨(q.1.1, ExtSimplex.map f.unop.toOrderHom q.1.2), q.2⟩)
      (q' := slotCentrePoint h₀ hle hj t z (ExtSimplex.map f.unop.toOrderHom s))
      (Prod.ext (congrArg (fun y ↦ euclid 0 (k + (n + 1)) ((0 : Fin 0 → ℝ), y))
        (congrFun (morseCentre_map h₀ hle j z.1 f) s)) rfl) :)

/-- The label of a member at a centre has this value. -/
theorem value_label_centre {L : SimplexCategoryᵒᵖ} (z : (morseSlot h₀ hle j t).obj L)
    (s : ExtSimplex L.unop.len) {x}
    (hx : (simplexMembers (morseStepFamily h₀ hle j z.1) s).label
      (0, morseCentre h₀ hle j z.1 s) = some x) :
    x.1.1.2 = slotMark h₀ hle hj t z s := by
  rw [label_simplexMembers_of_mem _ (mem_union_simplexMembers _
    ((isCentredFamily_morseCentre h₀ hle j z.1 hj).mem s))] at hx
  rw [← Option.some_injective _ hx]
  rfl

namespace SaddleGraph

variable {hj₀ : IsGoodOffHorizontal (baseMap 0 k (n + 1)) (filtrationCondition k n j)}
  {hle₀ : ∀ {U e v}, (filtrationCondition k n j).Good U e v →
    (slopeCondition k n (1 : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) j).Good U e v}

section Data

variable {G' : MarkCondition k (n + 1) (Mark k n)}
  {hle' : ∀ {U e v}, (filtrationCondition k n j).Good U e v → G'.Good U e v}

/-- **The data at the centre of a family in the coordinates of a saddle graph which lifts to it**:
they are new. -/
theorem exists_centreData_slotMark (hjn : j ≤ n + 1) {L : SimplexCategoryᵒᵖ}
    (z : (morseSlot hj₀ hle' j t).obj L) (Γ : SaddleGraph k n j L.unop.len)
    {ρ : ExtSimplex L.unop.len → ℝ}
    {near : Set ((Fin (k + (n + 1)) → ℝ) × ExtSimplex L.unop.len)}
    (h : Γ.IsLift (morseStepFamily hj₀ hle' j z.1).toPBordSimplex ρ near)
    (hc : Γ.centre = morseCentre hj₀ hle' j z.1) (s : ExtSimplex L.unop.len) :
    ∃ U e f c, ∃ E : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ),
      G'.Good U e (slotMark hj₀ hle' hjn t z s) ∧
      IsOrthoFrame (slotMark hj₀ hle' hjn t z s).2.1 f ∧
      IsFrameChart (prependTimesEquiv k (n + 1) '' U) (prependTimesEquiv k (n + 1) e) f c ∧
      fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0 ∧
      ¬ CriticalData.IsInFiltration j
        (criticalData c (readLabels (slotMark hj₀ hle' hjn t z s) f)) ∧
      (∀ i r, ((Γ.planeMatrix s + Γ.tiltMatrix s) * E.toLinearMap.toMatrix') r i =
        coordVector (k := k) (f i) r) ∧
      ∀ u v, (criticalData c (readLabels (slotMark hj₀ hle' hjn t z s) f)).hessian u v =
        (E.toLinearMap.toMatrix' *ᵥ u) ⬝ᵥ
          Γ.hessianMatrix s *ᵥ (E.toLinearMap.toMatrix' *ᵥ v) := by
  let σ := morseStepFamily hj₀ hle' j z.1
  set w := slotMark hj₀ hle' hjn t z s with hwdef
  let p : Canon.Bordism.Ambient (k + (n + 1)) := (0, morseCentre hj₀ hle' j z.1 s)
  have he : p ∈ (simplexMembers σ s).base.union := mem_union_simplexMembers σ
    ((isCentredFamily_morseCentre hj₀ hle' j z.1 hjn).mem s)
  obtain ⟨x, hx⟩ : ∃ x, (simplexMembers σ s).label p = some x :=
    ⟨_, label_simplexMembers_of_mem σ he⟩
  have hval : x.1.1.2 = w := value_label_centre hj₀ hle' hjn t z s hx
  have hgood : G'.Good
      (simplexMembers σ s).base.union p w := hval ▸ z.1.2.1.1 s p x hx
  have hnew : ¬ (filtrationCondition k n j).Good (simplexMembers σ s).base.union p w :=
    hval ▸ ((isCentredStep_morseChartSub hj₀ hle' j).isPoint_centre z.1 s).2 x hx
  obtain ⟨f, hf, c, hfc, hcrit, hn⟩ : ∃ f, IsOrthoFrame w.2.1 f ∧ ∃ c,
      IsFrameChart (prependTimesEquiv k (n + 1) '' (simplexMembers σ s).base.union)
        (prependTimesEquiv k (n + 1) p) f c ∧
      fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0 ∧
      ¬ CriticalData.IsInFiltration j (criticalData c (readLabels w f)) := by
    by_contra hne
    exact hnew fun f hf c hfc hcrit ↦ by_contra fun hn ↦ hne ⟨f, hf, c, hfc, hcrit, hn⟩
  -- near the centre the chart runs in the graph
  let S : Set (Canon.Bordism.Ambient (n + 1)) :=
    {y | y ∈ prependTimesEquiv k (n + 1) '' (simplexMembers σ s).base.union ∧
      (coordVector (k := k) y, s) ∈ near}
  have hnear : ∀ᶠ ξ in 𝓝 0, (coordVector (k := k) (c ξ), s) ∈ near := by
    refine ((contDiffAt_coordVector hfc).continuousAt.prodMk continuousAt_const).preimage_mem_nhds
      (h.isOpen_near.mem_nhds ?_)
    rw [hfc.apply_zero, coordVector, ContinuousLinearEquiv.symm_apply_apply]
    show (morseCentre hj₀ hle' j z.1 s, s) ∈ near
    rw [← hc]
    exact h.centre_mem_near s
  have hS : IsFrameChart S (prependTimesEquiv k (n + 1) p) f c :=
    ⟨hfc.apply_zero, hfc.eventually_mem.and hnear, hfc.contDiffAt_fst, hfc.contDiffAt_snd,
      hfc.fderiv_fst, hfc.fderiv_snd⟩
  obtain ⟨E, -, hframe, hH⟩ := Γ.exists_criticalData_centre s (S := S)
    (by
      rintro _ ⟨⟨q, hq, rfl⟩, hqn⟩
      refine ⟨Γ.coord (coordVector (k := k) (prependTimesEquiv k (n + 1) q)) s,
        (h.eq_point _ s ?_ hqn).2⟩
      rw [coordVector, ContinuousLinearEquiv.symm_apply_apply]
      obtain ⟨hq₀, hqM⟩ := mem_union_stableTuple.1 hq
      obtain ⟨q₁, q₂⟩ := q
      obtain rfl : q₁ = 0 := hq₀
      revert hqM
      show _ ∈ fibre σ.M s → _
      intro hqM
      convert hqM using 0
      exact Iff.rfl)
    hf hS hcrit (readLabels w f)
  have hE : ∀ u, E.toLinearMap.toMatrix' *ᵥ u = E u := fun u ↦ LinearMap.toMatrix'_mulVec _ u
  have hL : ∀ i r, ((Γ.planeMatrix s + Γ.tiltMatrix s) * E.toLinearMap.toMatrix') r i =
      coordVector (k := k) (f i) r := fun i r ↦ by
    have h := congrFun (hframe (Pi.single i 1)) r
    rw [← hE, mulVec_mulVec, mulVec_single_one] at h
    simpa [Pi.single_apply, ite_apply] using h.symm
  have hH' : ∀ u v, (criticalData c (readLabels w f)).hessian u v =
      (E.toLinearMap.toMatrix' *ᵥ u) ⬝ᵥ Γ.hessianMatrix s *ᵥ (E.toLinearMap.toMatrix' *ᵥ v) :=
    fun u v ↦ by rw [hH, hE, hE]
  exact ⟨_, _, f, c, E, hgood, hf, hfc, hcrit, hn, hL, hH'⟩

end Data

end SaddleGraph

end TangleGeneral.Higher
