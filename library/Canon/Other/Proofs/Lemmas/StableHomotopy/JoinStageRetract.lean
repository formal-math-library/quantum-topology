import Canon.Other.Proofs.Lemmas.StableHomotopy.JoinStageThom
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.UrysohnsLemma

/-!
# The stages of the join are neighbourhood retracts

When a compact space `K` is a retract of an open set of a finite dimensional real vector space,
the join of `L + 1` copies of `K` is a retract of an open set of `L + 1` copies of the product of
that space with the line: a point is read as the heights and the heights times the coordinates,
and near the image the heights are weighted by a bump function at the rescaled coordinates.

## Main results

* `Canon.StableHomotopy.JoinStage.exists_retract`
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval
open Filter Topology Set

namespace Cone

variable {G X : Type} [TopologicalSpace G] [TopologicalSpace X]

/-- A map into the cone on a compact space is continuous at a point over the vertex when its
height is. -/
theorem continuousAt_of_height_eq_zero [CompactSpace G] {f : X → Cone G} {x : X}
    (h₀ : height (f x) = 0) (h : ContinuousAt (fun y => height (f y)) x) : ContinuousAt f x := by
  intro S hS
  obtain ⟨O, hOS, hO, hxO⟩ := mem_nhds_iff.1 hS
  have hzero : ({0} : Set I) ×ˢ (univ : Set G) ⊆ (fun a : I × G => mk a.1 a.2) ⁻¹' O := by
    rintro ⟨t, g⟩ ⟨rfl : t = 0, -⟩
    show mk 0 g ∈ O
    obtain ⟨⟨s, k⟩, hk⟩ := Quotient.exists_rep (f x)
    have : s = 0 := by rw [← hk] at h₀; exact h₀
    subst this
    rw [mk_zero g k]
    exact (show mk 0 k = f x from hk) ▸ hxO
  obtain ⟨T, V, hT, -, h0T, hV, hTV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ (hO.preimage continuous_mk) hzero
  have hmem : height (f x) ∈ T := by rw [h₀]; exact h0T rfl
  refine mem_map.2 (mem_of_superset (h (hT.mem_nhds hmem)) fun y hy => hOS ?_)
  obtain ⟨⟨s, k⟩, hk⟩ := Quotient.exists_rep (f y)
  rw [← hk]
  refine hTV (show (s, k) ∈ T ×ˢ V from ⟨?_, hV (mem_univ k)⟩)
  have : height (f y) ∈ T := hy
  rwa [← hk] at this

end Cone

namespace JoinStage

variable {K : Type} [TopologicalSpace K] [CompactSpace K]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A point of the cone as its height and the height times the coordinates. -/
def conePosition (e : K → E) : Cone K → ℝ × E :=
  Quotient.lift (fun a => ((a.1 : ℝ), (a.1 : ℝ) • e a.2)) fun a b h => by
    rcases h with rfl | ⟨ha, hb⟩
    · rfl
    · simp [ha, hb]

/-- A point of a stage as the heights and the heights times the coordinates. -/
def position (e : K → E) {L : ℕ} (x : JoinStage K L) : Fin (L + 1) → ℝ × E :=
  fun i => conePosition e (x.1 i)

omit [CompactSpace K] in
theorem continuous_position {e : K → E} (he : Continuous e) (L : ℕ) :
    Continuous (position e : JoinStage K L → Fin (L + 1) → ℝ × E) :=
  continuous_pi fun i => (Continuous.quotient_lift
    (f := fun a : I × K => ((a.1 : ℝ), (a.1 : ℝ) • e a.2))
    ((continuous_subtype_val.comp continuous_fst).prodMk
      ((continuous_subtype_val.comp continuous_fst).smul (he.comp continuous_snd))) _).comp
        ((continuous_apply i).comp continuous_subtype_val)

omit [TopologicalSpace K] [CompactSpace K] in
private theorem weight_nonneg (β : E → ℝ) (h : ∀ y, β y ∈ Icc (0 : ℝ) 1) (p : ℝ × E) :
    0 ≤ max p.1 0 * β (p.1⁻¹ • p.2) ∧ max p.1 0 * β (p.1⁻¹ • p.2) ≤ max p.1 0 :=
  ⟨mul_nonneg (le_max_right _ _) (h _).1, mul_le_of_le_one_right (le_max_right _ _) (h _).2⟩

omit [TopologicalSpace K] [CompactSpace K] in
private theorem continuous_weight {β : E → ℝ} (hβ : Continuous β)
    (h : ∀ y, β y ∈ Icc (0 : ℝ) 1) :
    Continuous fun p : ℝ × E => max p.1 0 * β (p.1⁻¹ • p.2) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : p.1 = 0
  · show Tendsto _ _ (𝓝 (max p.1 0 * β (p.1⁻¹ • p.2)))
    rw [hp, max_self, zero_mul]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun q => (weight_nonneg β h q).1) fun q => (weight_nonneg β h q).2
    exact ((continuous_fst.max continuous_const).tendsto p).trans_eq (by simp [hp])
  · exact (continuous_fst.max continuous_const).continuousAt.mul
      (hβ.continuousAt.comp
        ((continuous_fst.continuousAt.inv₀ hp).smul continuous_snd.continuousAt))

/-- When `K` is a retract of an open set, so is each stage of the join. -/
theorem exists_retract [FiniteDimensional ℝ E] [Nonempty K] {e : K → E} (he : Continuous e)
    {U : Set E} (hU : IsOpen U) (hKU : range e ⊆ U) {r : E → K} (hr : ContinuousOn r U)
    (hre : ∀ k, r (e k) = k) (L : ℕ) :
    ∃ (V : Set (Fin (L + 1) → ℝ × E)) (R : (Fin (L + 1) → ℝ × E) → JoinStage K L),
      IsOpen V ∧ range (position e : JoinStage K L → _) ⊆ V ∧ ContinuousOn R V ∧
        ∀ x, R (position e x) = x := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨β, hone, hzero, -, hβ⟩ := exists_continuous_one_zero_of_isCompact (isCompact_range he)
    hU.isClosed_compl (disjoint_compl_right_iff_subset.2 hKU)
  let w : ℝ × E → ℝ := fun p => max p.1 0 * β (p.1⁻¹ • p.2)
  have hw : Continuous w := continuous_weight β.continuous hβ
  have hw₀ : ∀ p, 0 ≤ w p := fun p => (weight_nonneg β hβ p).1
  let W : (Fin (L + 1) → ℝ × E) → ℝ := fun x => ∑ i, w (x i)
  have hW : Continuous W := continuous_finsetSum _ fun i _ => hw.comp (continuous_apply i)
  let height' : (Fin (L + 1) → ℝ × E) → Fin (L + 1) → I := fun x i =>
    Set.projIcc 0 1 zero_le_one (w (x i) / W x)
  let k₀ : K := Classical.arbitrary K
  let p₀ : JoinStage K L := ⟨fun i => Cone.mk (if i = 0 then 1 else 0) k₀,
    by simp [apply_ite Subtype.val]⟩
  have hheight : ∀ x, 0 < W x → ∀ i, (height' x i : ℝ) = w (x i) / W x := fun x hx i =>
    congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨div_nonneg (hw₀ _) hx.le,
      (div_le_one hx).2
      (Finset.single_le_sum (f := fun i => w (x i)) (fun j _ => hw₀ _) (Finset.mem_univ i))⟩)
  let R : (Fin (L + 1) → ℝ × E) → JoinStage K L := fun x =>
    if hx : 0 < W x then ⟨fun i => Cone.mk (height' x i) (r ((x i).1⁻¹ • (x i).2)), by
      simp only [Cone.height_mk, hheight x hx]
      rw [← Finset.sum_div]
      exact div_self hx.ne'⟩ else p₀
  have hwpos : ∀ c : Cone K, w (conePosition e c) = Cone.height c := fun c => by
    induction c using Quotient.inductionOn with
    | _ a =>
      show max (a.1 : ℝ) 0 * β ((a.1 : ℝ)⁻¹ • (a.1 : ℝ) • e a.2) = (a.1 : ℝ)
      rw [max_eq_left a.1.2.1]
      by_cases ha : (a.1 : ℝ) = 0
      · rw [ha, zero_mul]
      · rw [inv_smul_smul₀ ha, show β (e a.2) = 1 from hone ⟨a.2, rfl⟩, mul_one]
  have hWpos : ∀ x : JoinStage K L, W (position e x) = 1 := fun x =>
    (Finset.sum_congr rfl fun i _ => hwpos (x.1 i)).trans x.2
  refine ⟨{x | 0 < W x}, R, isOpen_lt continuous_const hW, ?_, ?_, fun x => ?_⟩
  · rintro _ ⟨x, rfl⟩
    show 0 < W _
    rw [hWpos]
    exact one_pos
  · refine continuousOn_iff_continuous_domRestrict.2 (continuous_induced_rng.2
      (continuous_pi fun i => ?_))
    show Continuous fun x : {x | 0 < W x} => (R x).1 i
    have e₁ : (fun x : {x | 0 < W x} => (R x).1 i) =
        fun x => Cone.mk (height' x.1 i) (r ((x.1 i).1⁻¹ • (x.1 i).2)) := funext fun x => by
      simp only [R, dif_pos (show 0 < W x.1 from x.2)]
    rw [e₁]
    have hh : Continuous fun x : {x | 0 < W x} => height' x.1 i :=
      continuous_projIcc.comp (((hw.comp (continuous_apply i)).comp continuous_subtype_val).div₀
        (hW.comp continuous_subtype_val) fun x => (show 0 < W x.1 from x.2).ne')
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : w (x.1 i) = 0
    · exact Cone.continuousAt_of_height_eq_zero (by simp [height', hx]) hh.continuousAt
    · have ht : (x.1 i).1 ≠ 0 := fun h => hx (by simp [w, h])
      have hmem : (x.1 i).1⁻¹ • (x.1 i).2 ∈ U := by
        by_contra h
        exact hx (by simp [w, hzero h])
      have hp : Continuous fun y : {x | 0 < W x} => y.1 i :=
        (continuous_apply i).comp continuous_subtype_val
      have hq : ContinuousAt (fun y : {x | 0 < W x} => (y.1 i).1⁻¹ • (y.1 i).2) x :=
        (hp.fst.continuousAt.inv₀ ht).smul hp.snd.continuousAt
      exact Cone.continuous_mk.continuousAt.comp (hh.continuousAt.prodMk
        (ContinuousAt.comp_of_eq (hr.continuousAt (hU.mem_nhds hmem)) hq rfl))
  · have h1 : 0 < W (position e x) := by rw [hWpos]; exact one_pos
    refine Subtype.ext (funext fun i => ?_)
    simp only [R, dif_pos h1]
    have hwi : (height' (position e x) i : ℝ) = Cone.height (x.1 i) := by
      rw [hheight _ h1, hWpos, div_one]
      exact hwpos _
    generalize height' (position e x) i = t at hwi ⊢
    show Cone.mk t (r ((conePosition e (x.1 i)).1⁻¹ • (conePosition e (x.1 i)).2)) = x.1 i
    revert hwi
    induction x.1 i using Quotient.inductionOn with
    | _ a =>
      intro hwi
      have ht : t = a.1 := Subtype.ext hwi
      subst ht
      refine Cone.mk_eq_mk.2 ⟨rfl, ?_⟩
      by_cases ha : (a.1 : ℝ) = 0
      · exact Or.inl (Subtype.ext ha)
      · refine Or.inr ?_
        show r ((a.1 : ℝ)⁻¹ • (a.1 : ℝ) • e a.2) = a.2
        rw [inv_smul_smul₀ ha, hre]

end JoinStage

end StableHomotopy

end Canon

end
