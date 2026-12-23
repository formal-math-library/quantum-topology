import Canon.TangleGeneral.Continuous.Proofs.Marked.Model
import Canon.TangleGeneral.Continuous.Proofs.MovedMember

/-!
# Small moves keep an open condition on marked points

Moves of the times supported over a compact part of the boxes, trivial at the vector zero, keep
an open condition on the points of a family of marked members for all small vectors: off the
support nothing changes, and over it the good points form an open set.

## Main results

* `TangleGeneral.Continuous.exists_isMarkedAt_movedMember`.
-/

open Set Filter Canon.Bordism HigherBord
open CobordismLow (totalSet)
open CobordismLow.Generic (Move)
open scoped Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Continuous

variable {k n : ℕ} {V : Type} [TopologicalSpace V] {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k n)} {K : Fin (k + n) → ℕ} {Q C : Type} [TopologicalSpace Q]
  [NormedAddCommGroup C] [NormedSpace ℝ C] {G : MarkCondition k n V}

/-- **Off the support nothing changes**: a move keeps goodness at the points off the compact
part over which it is supported. -/
private theorem good_movedMember_of_notMem [T2Space Q] (F : Move (k + n) 0 (Q × C))
    (hF : ∀ x s, F.change (x, (s, 0)) = 0) {T : Set ((Fin (k + n) → ℝ) × Q)} (hT : IsCompact T)
    (hsupp : ∀ x s c, (x.2, s) ∉ T → F.change (x, (s, c)) = 0)
    {μ : TangMember (markProj π V) K} {s : Q} {c : C} {e₀ : Canon.Bordism.Ambient (k + n)}
    {a : V} (hT₀ : (e₀.2, s) ∉ T) (h : G.Good μ.base.union e₀ a) :
    G.Good (movedMember F hF (s, c) μ).base.union (movedPoint F (s, c) e₀) a := by
  have hfix : ∀ y, (y.2, s) ∉ T → movedPoint F (s, c) y = y := fun y hy ↦ by
    change y + inclLinear (k + n) 0 (F.change (projLinear (k + n) 0 y, (s, c))) = y
    rw [hsupp _ _ _ hy, map_zero, add_zero]
  rw [hfix e₀ hT₀]
  refine G.good_congr ?_ h
  rw [union_movedMember]
  have hT' : IsOpen {y : Canon.Bordism.Ambient (k + n) | (y.2, s) ∉ T} :=
    (hT.isClosed.preimage (continuous_snd.prodMk continuous_const)).isOpen_compl
  have hback : Continuous (unmovedPoint F (s, c)) := continuous_fst.comp
    (F.homeo.symm.continuous.comp (Continuous.prodMk_left _))
  have he₀' : unmovedPoint F (s, c) e₀ = e₀ :=
    (congrArg (unmovedPoint F (s, c)) (hfix e₀ hT₀)).symm.trans
      (unmovedPoint_movedPoint F _ e₀)
  filter_upwards [hT'.eventually_mem hT₀,
    hback.continuousAt.eventually (hT'.eventually_mem (x := unmovedPoint F (s, c) e₀)
      (by rw [he₀']; exact hT₀))] with y hy hy'
  constructor
  · exact fun h ↦ ⟨y, h, hfix y hy⟩
  · rintro ⟨x, hx, rfl⟩
    rw [unmovedPoint_movedPoint] at hy'
    rwa [hfix x hy']

/-- The moved points at which the label is good form an open set of points and vectors. -/
private theorem isOpen_setOf_good_moved (hG : G.IsOpenCondition)
    {v : Q → TangMember (markProj π V) K} (hv : IsTangFamily v)
    (F : Move (k + n) 0 (Q × C)) (hF : ∀ x s, F.change (x, (s, 0)) = 0)
    (J : ParamFamily n (k + n) 1 K Q) (hJ : J.member = fun s ↦ (v s).base)
    (hfam : IsParamFamilyIn n 0 (J.grid.pull ContinuousMap.fst)
      (F.apply '' (Prod.map id Prod.fst ⁻¹' J.part 0))) :
    IsOpen {b : ↥(J.part 0) × C | ∀ z,
      (movedMember F hF (b.1.1.2, b.2) (v b.1.1.2)).label
          (movedPoint F (b.1.1.2, b.2) b.1.1.1) = some z →
        G.Good (movedMember F hF (b.1.1.2, b.2) (v b.1.1.2)).base.union
          (movedPoint F (b.1.1.2, b.2) b.1.1.1) z.1.1.2} := by
  let μ : Q × C → TangMember (markProj π V) K := fun p ↦ movedMember F hF p (v p.1)
  have hμ : IsTangFamily μ := isTangFamily_movedMember F hF J hJ hv hfam
  obtain ⟨w, hw, hwμ⟩ := hμ.exists_label
  set A := F.apply '' (Prod.map id Prod.fst ⁻¹' J.part 0)
  let S : Set (((Fin 0 → ℝ) × (Fin (k + n) → ℝ)) × (Q × C)) := paramIncl 0 ⁻¹' A
  have hA : ∀ p e, e ∈ (μ p).base.union ↔ (e, p) ∈ A := fun p e ↦ by
    rw [union_movedMember, ← fibre_image_apply_pull F J hJ]
    rfl
  have hfib : ∀ p, (μ p).base.union = inclLinear (k + n) 0 '' {x | (x, p) ∈ S} := fun p ↦ by
    refine subset_antisymm (fun e he ↦ ?_) (image_subset_iff.2 fun x hx ↦ ?_)
    · have he' := (hA p e).1 he
      have hin := paramIncl_projLinear (hfam.eq_zero _ he')
      refine ⟨projLinear (k + n) 0 e, ?_, ?_⟩
      · change paramIncl 0 (projLinear (k + n) 0 e, p) ∈ A
        rwa [hin]
      · rw [paramIncl_eq] at hin
        exact congrArg Prod.fst hin
    · have hx' : paramIncl 0 (x, p) ∈ A := hx
      rw [paramIncl_eq] at hx'
      exact (hA p _).2 hx'
  have hpt : ∀ q : ↥S, inclLinear (k + n) 0 q.1.1 ∈ (μ q.1.2).base.union := fun q ↦ by
    rw [hfib]
    exact ⟨q.1.1, q.2, rfl⟩
  let u : ↥S → V := fun q ↦ (w ⟨(inclLinear (k + n) 0 q.1.1, q.1.2), hpt q⟩).1.1.2
  have hu : Continuous u := continuous_snd.comp (continuous_fst.comp (continuous_subtype_val.comp
    (hw.comp ((((inclLinear (k + n) 0).continuous.comp
      (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _))))
  let O : Set ↥S := {q | G.Good (inclLinear (k + n) 0 '' {x | (x, q.1.2) ∈ S})
    (inclLinear (k + n) 0 q.1.1) (u q)}
  have hO : IsOpen O := hG _ S hfam.isFibrewiseSubmanifold u hu
  have hgood : ∀ q : ↥S, q ∈ O ↔ ∀ z, (μ q.1.2).label (inclLinear (k + n) 0 q.1.1) = some z →
      G.Good (μ q.1.2).base.union (inclLinear (k + n) 0 q.1.1) z.1.1.2 := fun q ↦ by
    have h₁ := (hwμ ⟨(_, q.1.2), hpt q⟩).1
    change G.Good _ _ _ ↔ _
    rw [hfib]
    refine ⟨fun h z hz ↦ ?_, fun h ↦ h _ h₁⟩
    rw [← Option.some_injective _ (h₁.symm.trans hz)]
    exact h
  have hmov : ∀ (a : ↥(J.part 0)) (c : C),
      (projLinear (k + n) 0 (movedPoint F (a.1.2, c) a.1.1), (a.1.2, c)) ∈ S := fun a c ↦ by
    have h : (movedPoint F (a.1.2, c) a.1.1, (a.1.2, c)) ∈ A := ⟨(a.1.1, (a.1.2, c)), a.2, rfl⟩
    change paramIncl 0 _ ∈ A
    rw [paramIncl_projLinear (hfam.eq_zero _ h)]
    exact h
  let Φ : ↥(J.part 0) × C → ↥S := fun b ↦ ⟨_, hmov b.1 b.2⟩
  have hΦ : Continuous Φ := by
    have hp : Continuous fun b : ↥(J.part 0) × C ↦
        ((b.1.1.1, (b.1.1.2, b.2)) : Canon.Bordism.Ambient (k + n) × (Q × C)) := by fun_prop
    exact ((((projLinear (k + n) 0).continuous.comp (continuous_fst.comp
      (F.homeo.continuous.comp hp))).prodMk (continuous_snd.comp hp)).subtype_mk _)
  have hincl : ∀ b, inclLinear (k + n) 0 (Φ b).1.1 = movedPoint F (b.1.1.2, b.2) b.1.1.1 :=
    fun b ↦ by
      have h : (movedPoint F (b.1.1.2, b.2) b.1.1.1, (b.1.1.2, b.2)) ∈ A :=
        ⟨(b.1.1.1, (b.1.1.2, b.2)), b.1.2, rfl⟩
      have hin := paramIncl_projLinear (hfam.eq_zero _ h)
      rw [paramIncl_eq] at hin
      exact congrArg Prod.fst hin
  convert hO.preimage hΦ using 1
  ext b
  refine Iff.symm ((hgood (Φ b)).trans ?_)
  rw [hincl]
  rfl

/-- **Small moves keep an open condition.** Moves trivial at the vector zero and supported over a
compact part of the boxes carry marked members to marked members at all small vectors. -/
theorem exists_isMarkedAt_movedMember [T2Space Q] (hG : G.IsOpenCondition)
    {v : Q → TangMember (markProj π V) K} (hv : IsMarkedFamily G v)
    (F : Move (k + n) 0 (Q × C)) (hF : ∀ x s, F.change (x, (s, 0)) = 0)
    (J : ParamFamily n (k + n) 1 K Q) (hJ : J.member = fun s ↦ (v s).base)
    (hfam : IsParamFamilyIn n 0 (J.grid.pull ContinuousMap.fst)
      (F.apply '' (Prod.map id Prod.fst ⁻¹' J.part 0)))
    {T : Set ((Fin (k + n) → ℝ) × Q)} (hT : IsCompact T) (hTJ : T ⊆ J.grid.box)
    (hsupp : ∀ x s c, (x.2, s) ∉ T → F.change (x, (s, c)) = 0) :
    ∃ ε > 0, ∀ s c, ‖c‖ < ε → IsMarkedAt G (movedMember F hF (s, c) (v s)) := by
  have hunion : ∀ s, (v s).base.union = {e | (e, s) ∈ J.part 0} := fun s ↦ by
    rw [← congrFun hJ]
    exact subset_antisymm (iUnion_subset fun β ↦ by rw [Subsingleton.elim β 0]; rfl)
      (subset_iUnion (J.member s).part 0)
  obtain ⟨N, hN⟩ := J.isFamily 0
  have h0 : IsParamFamilyIn n 0 J.grid (J.part 0) := isParamFamilyIn_zero hN fun q hq ↦
    hv.isTangFamily.fst_eq_zero q.2 q.1 ((hunion q.2).symm.subset hq)
  -- a uniform bound over the compact part
  let K₀ : Set ↥(J.part 0) := {a | paramTime a.1 ∈ T}
  have hK₀ : IsCompact K₀ := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    convert h0.proper hT hTJ using 1
    ext q
    exact ⟨fun ⟨a, ha, h⟩ ↦ h ▸ ⟨a.2, ha⟩, fun ⟨h, h'⟩ ↦ ⟨⟨q, h⟩, h', rfl⟩⟩
  obtain ⟨U₁, U₂, -, hU₂, hKU, h0U, hUO⟩ := generalized_tube_lemma hK₀
    (isCompact_singleton (x := (0 : C)))
    (isOpen_setOf_good_moved hG hv.isTangFamily F hF J hJ hfam) (by
      rintro ⟨a, c⟩ ⟨-, rfl : c = 0⟩ z hz
      rw [movedMember_zero] at hz ⊢
      exact hv.good _ _ z hz)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU₂ 0 (h0U rfl)
  refine ⟨ε, hε, fun s c hc e z hz ↦ ?_⟩
  -- the point before the move
  have he := (isTangFamily_movedMember F hF J hJ hv.isTangFamily hfam).mem_union (s := (s, c)) hz
  rw [union_movedMember] at he
  obtain ⟨e₀, he₀, rfl⟩ := he
  have ha : (e₀, s) ∈ J.part 0 := (hunion s).subset he₀
  by_cases hT₀ : paramTime (e₀, s) ∈ T
  · exact hUO (mk_mem_prod (hKU (show (⟨_, ha⟩ : ↥(J.part 0)) ∈ K₀ from hT₀))
      (hball (mem_ball_zero_iff.2 hc))) z hz
  · obtain ⟨z', hz', rfl⟩ := Option.map_eq_some_iff.1 hz
    rw [unmovedPoint_movedPoint] at hz'
    exact good_movedMember_of_notMem F hF hT hsupp hT₀ (hv.good s e₀ z' hz')

end TangleGeneral.Continuous
