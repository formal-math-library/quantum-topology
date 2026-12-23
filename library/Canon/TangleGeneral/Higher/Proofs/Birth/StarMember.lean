import Canon.Lemmas.Bordism.Higher.StrSimplex
import Canon.Lemmas.Tangle.Higher.Colimit.EquivalenceFibre
import Canon.TangleGeneral.Continuous.Proofs.Simplex
import Canon.TangleGeneral.Higher.Proofs.Birth.StarCover

/-!
# Stars, read at one member

The fold of a family at a point is seen by the tangent space of the member through it.  So that
the member is a star, in the sense of one rising point of the fold at the centre of each interval
of the last time, is a property of the member alone.  Narrower intervals with the same centres
lose none of these points, as the fold avoids the intervals of the horizontal directions, so for
the trimmed family, once its members have charts, it is the star at every level.

## Main definitions

* `TangleGeneral.Higher.memberTangents μ y`: the tangent space of a member at a position.
* `TangleGeneral.Higher.IsStarMember μ`: **the member is a star.**

## Main results

* `TangleGeneral.Higher.memberTangents_simplexMembers`: the vertical spaces of the family.
* `TangleGeneral.Higher.HasMemberCharts.exists_slope`: the slope along the fold.
* `TangleGeneral.Higher.isStarMember_simplexMembers_iff`: stars of narrower intervals.
-/

open Set Filter Canon.Bordism HigherBord HigherTangle
open CobordismGeneral (axisRestriction)
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Continuous
open scoped ContDiff Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

section Member

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {K : Fin (k + (n + 1)) → ℕ}

/-- The positions of the points of a member, as a subset of the Euclidean space. -/
def memberFibre (μ : TangMember π K) : Set (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))) :=
  ofEuclid (k + (n + 1)) ⁻¹' μ.base.union

/-- **The tangent space of a member** at a position. -/
def memberTangents (μ : TangMember π K) (y : Fin (k + (n + 1)) → ℝ) :
    Submodule ℝ (Fin (k + (n + 1)) → ℝ) :=
  (tangentSpace (memberFibre μ) (euclid 0 (k + (n + 1)) (0, y))).map
    ((LinearMap.snd ℝ (Fin 0 → ℝ) (Fin (k + (n + 1)) → ℝ)).comp
      (euclid 0 (k + (n + 1))).symm.toLinearEquiv.toLinearMap)

/-- The points of a member at a value of the last time where the tangent space does not submerse
onto the axis direction and the last time. -/
def memberFoldPoints (μ : TangMember π K) (v : ℝ) : Set (Fin (k + (n + 1)) → ℝ) :=
  {y | euclid 0 (k + (n + 1)) (0, y) ∈ memberFibre μ ∧ y (Fin.last (k + n)) = v ∧
    ∀ u ∈ memberTangents μ y, ∀ w ∈ memberTangents μ y,
      u (axisDir k n) * w (Fin.last (k + n)) = w (axisDir k n) * u (Fin.last (k + n))}

/-- **The member is a star**: at the centre of each interval of the last time it has exactly one
point of the fold, and the last time rises with the axis direction there. -/
def IsStarMember (μ : TangMember π K) : Prop :=
  ∀ j, (∃! y, y ∈ memberFoldPoints μ
      ((μ.base.lo (Fin.last (k + n)) j + μ.base.hi (Fin.last (k + n)) j) / 2)) ∧
    ∀ y ∈ memberFoldPoints μ
        ((μ.base.lo (Fin.last (k + n)) j + μ.base.hi (Fin.last (k + n)) j) / 2),
      ∀ u ∈ memberTangents μ y, u (axisDir k n) ≠ 0 →
        0 < u (axisDir k n) * u (Fin.last (k + n))

variable {l : ℕ} (σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart π) K l)

/-- The positions of the points of a member of a simplex are its fibre. -/
theorem memberFibre_simplexMembers (s : ExtSimplex l) :
    memberFibre (simplexMembers σ s) = fibre σ.toPBordSimplex.M s := by
  ext v
  refine mem_union_stableTuple.trans ?_
  rw [toEuclid_ofEuclid, and_iff_right]
  exact funext fun j ↦ by simp [ofEuclid, inclLinear]

/-- **The tangent space of a member is the vertical space of the family.** -/
theorem memberTangents_simplexMembers {y : Fin (k + (n + 1)) → ℝ} {s : ExtSimplex l}
    (hy : ((0 : Fin 0 → ℝ), y, s) ∈ σ.toPBordSimplex.M) :
    memberTangents (simplexMembers σ s) y =
      verticalCoords σ.toPBordSimplex.M ((0 : Fin 0 → ℝ), y, s) := by
  rw [memberTangents, memberFibre_simplexMembers,
    Bridge.tangentSpace_fibre_bord σ.toPBordSimplex hy]
  rw [verticalPlane, ← Submodule.map_comp, verticalCoords]
  exact congrArg (fun f ↦ (verticalSpace _ _).map f) (LinearMap.ext fun u ↦ by simp)

end Member

variable {k n l : ℕ} {p : Fin (n + 1)} {K : Fin (k + (n + 1)) → ℕ}

/-- **The slope along the fold**: at a point of the fold of a family whose members have charts the
last time of the vertical vectors is their axis component times the derivative of the value. -/
theorem HasMemberCharts.exists_slope {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l}
    (hc : HasMemberCharts σ p) (hn : 1 ≤ n) {z : ℝ × ExtSimplex l} {y : Fin (k + (n + 1)) → ℝ}
    (hy : y ∈ foldPoints σ z) :
    (∀ u ∈ verticalCoords σ.M ((0 : Fin 0 → ℝ), y, z.2), u (Fin.last (k + n)) =
        u (axisDir k n) * deriv (fun Y ↦ foldValue σ (Y, z.2)) z.1) ∧
      ∃ u ∈ verticalCoords σ.M ((0 : Fin 0 → ℝ), y, z.2), u (axisDir k n) = 1 := by
  obtain ⟨hyM, hfold, hyX⟩ := hy
  obtain ⟨dom, φ, F, sh, h⟩ := hc z.2
  have h' : IsBirthChart p (memberOverPoint σ.M z.2 ∩ {y | y.2.1 ∈ univ}) dom φ F sh := by
    simpa using h
  obtain ⟨V, dom', φ', F', sh', -, hyV, -, hch, -, -, -, -⟩ :=
    exists_isBirthChart_near σ isOpen_univ h' isCompact_singleton (subset_univ {y})
      fun _ e ↦ (mem_singleton_iff.1 e).symm ▸ hyM
  obtain ⟨x, hx, rfl⟩ := (hch.mem_iff y z.2).1 ⟨hyM, hyV y rfl⟩
  obtain rfl : x = Pi.single p z.1 := (hch.eq_single_of_isFoldTangent hn inter_subset_left hx
    hfold).trans (by rw [← hyX, hch.part_axisDir hn hx])
  have hF : ContDiff ℝ ∞ fun e ↦ F' (e, z.2.1) :=
    hch.contDiff_height.comp (contDiff_id.prodMk contDiff_const)
  have hev : (fun Y ↦ foldValue σ (Y, z.2)) =ᶠ[𝓝 z.1]
      axisRestriction (fun e ↦ F' (e, z.2.1)) p := by
    filter_upwards [((continuous_single (A := fun _ : Fin (n + 1) ↦ ℝ) p).prodMk
      (continuous_const (y := z.2.1))).continuousAt.preimage_mem_nhds
        (hch.isOpen.mem_nhds hx)] with Y hY
    exact (hc.foldValue_eq_last hn (z := (Y, z.2)) ⟨inter_subset_left ((hch.mem_iff _ z.2).2
      ⟨_, hY, rfl⟩), hch.isFoldTangent_single hn inter_subset_left hY,
      (hch.part_axisDir hn hY).trans (by simp)⟩).trans (hch.last_eq _ hY)
  have hrow : ∀ v, fderiv ℝ (fun e ↦ φ' (e, z.2.1)) (Pi.single p z.1) v (axisDir k n) = v p :=
    fun v ↦ (hch.fderiv_coord hx _ (fun e he ↦ hch.part_axisDir hn he) v).trans
      (DFunLike.congr_fun (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (n + 1) ↦ ℝ) p).hasFDerivAt.fderiv v)
  rw [hch.verticalCoords_eq_range inter_subset_left hx, hev.deriv_eq]
  refine ⟨?_, _, ⟨Pi.single p 1, rfl⟩, (hrow _).trans (by simp)⟩
  rintro u ⟨v, rfl⟩
  rw [ContinuousLinearMap.coe_coe, hch.fderiv_coord hx _ (fun e he ↦ hch.last_eq _ he), hrow,
    (hch.isAxisFunction z.2.1).fderiv_single (hF.differentiable (by simp))]

section Family

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  (σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart π) K l)
  (τ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l)
  (hM : τ.M = σ.toPBordSimplex.M ∩ Prod.snd ⁻¹' boxFamily τ.I)
  (hlo : ∀ i j s, (σ.toPBordSimplex.I i).a j s ≤ (τ.I i).a j s)
  (hhi : ∀ i j s, (τ.I i).b j s ≤ (σ.toPBordSimplex.I i).b j s)
  (hmid : ∀ j s, (τ.I (Fin.last (k + n))).a j s + (τ.I (Fin.last (k + n))).b j s =
    (σ.toPBordSimplex.I (Fin.last (k + n))).a j s + (σ.toPBordSimplex.I (Fin.last (k + n))).b j s)
include hM hlo hhi hmid

omit hmid in
/-- **The points of the fold at the centres** are those of each family of narrower intervals. -/
theorem mem_memberFoldPoints_centre_iff (hn : 1 ≤ n) {s : ExtSimplex l}
    (j : Fin (K (Fin.last (k + n)) + 1)) {y : Fin (k + (n + 1)) → ℝ} :
    y ∈ memberFoldPoints (simplexMembers σ s)
        (((τ.I (Fin.last (k + n))).a j s + (τ.I (Fin.last (k + n))).b j s) / 2) ↔
      y ∈ foldPoints τ (y (axisDir k n), s) ∧ y (Fin.last (k + n)) =
        ((τ.I (Fin.last (k + n))).a j s + (τ.I (Fin.last (k + n))).b j s) / 2 := by
  set σ₀ := σ.toPBordSimplex
  have hfib : euclid 0 (k + (n + 1)) (0, y) ∈ memberFibre (simplexMembers σ s) ↔
      ((0 : Fin 0 → ℝ), y, s) ∈ σ₀.M := by
    rw [memberFibre_simplexMembers]
    exact Iff.rfl
  have hfold : ((0 : Fin 0 → ℝ), y, s) ∈ σ₀.M →
      ((∀ u ∈ memberTangents (simplexMembers σ s) y, ∀ w ∈ memberTangents (simplexMembers σ s) y,
        u (axisDir k n) * w (Fin.last (k + n)) = w (axisDir k n) * u (Fin.last (k + n))) ↔
        IsFoldTangent σ₀.M ((0 : Fin 0 → ℝ), y, s)) := fun hy ↦ by
    rw [memberTangents_simplexMembers σ hy]
    exact ⟨fun h u hu w hw ↦ h _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩,
      fun h _ ⟨u, hu, e⟩ _ ⟨w, hw, e'⟩ ↦ e ▸ e' ▸ h u hu w hw⟩
  have hvert : (y, s) ∈ boxFamily τ.I → verticalSpace τ.M ((0 : Fin 0 → ℝ), y, s) =
      verticalSpace σ₀.M ((0 : Fin 0 → ℝ), y, s) := fun hb ↦ by
    rw [hM]
    exact verticalSpace_inter_box _ _ hb
  constructor
  · rintro ⟨hy, hv, hf⟩
    rw [hfib] at hy
    rw [hfold hy] at hf
    have hb : (y, s) ∈ boxFamily τ.I := fun i ↦ by
      by_cases hi : i = Fin.last (k + n)
      · subst hi
        show y (Fin.last (k + n)) ∈ Ioo _ _
        have := (τ.I (Fin.last (k + n))).lt j s
        have := (τ.I (Fin.last (k + n))).a_mono _ _ (Fin.zero_le j) s
        have := (τ.I (Fin.last (k + n))).b_mono _ _ (Fin.le_last j) s
        rw [hv]
        constructor <;> linarith
      · have hb₀ := σ₀.subset_box _ hy i
        have hnot := hf.notMem_interval hn hy hi
        have h₀ : (σ₀.I i).b 0 s < y i := not_le.1 fun e ↦ hnot 0 ⟨hb₀.1.le, e⟩
        have h₁ : y i < (σ₀.I i).a (Fin.last _) s := not_le.1 fun e ↦ hnot _ ⟨e, hb₀.2.le⟩
        exact ⟨(((τ.I i).lt 0 s).trans_le (hhi i 0 s)).trans h₀,
          h₁.trans_le ((hlo i _ s).trans ((τ.I i).lt _ s).le)⟩
    refine ⟨⟨by rw [hM]; exact ⟨hy, hb⟩, ?_, rfl⟩, hv⟩
    simpa only [IsFoldTangent, hvert hb] using hf
  · rintro ⟨⟨hy, hf, -⟩, hv⟩
    rw [hM] at hy
    exact ⟨hfib.2 hy.1, hv, (hfold hy.1).2 (by simpa only [IsFoldTangent, hvert hy.2] using hf)⟩

/-- **Stars read at the members**: for narrower intervals with the same centres of the last time
whose members have charts, the member is a star exactly when it is one at every level. -/
theorem isStarMember_simplexMembers_iff (hn : 1 ≤ n) (hc : HasMemberCharts τ p)
    (s : ExtSimplex l) : IsStarMember (simplexMembers σ s) ↔ IsStarAt τ s := by
  rw [hc.isStarAt_iff_centre hn]
  refine forall_congr' fun j ↦ ?_
  set v := ((τ.I (Fin.last (k + n))).a j s + (τ.I (Fin.last (k + n))).b j s) / 2 with hvdef
  have hc₀ : ((simplexMembers σ s).base.lo (Fin.last (k + n)) j +
      (simplexMembers σ s).base.hi (Fin.last (k + n)) j) / 2 = v :=
    congrArg (· / 2) (hmid j s).symm
  rw [hc₀]
  have hiff := fun y ↦ mem_memberFoldPoints_centre_iff σ τ hM hlo hhi hn (s := s) j (y := y)
  simp only [← hvdef] at hiff
  have hslope : ∀ y, y ∈ foldPoints τ (y (axisDir k n), s) →
      ((∀ u ∈ memberTangents (simplexMembers σ s) y, u (axisDir k n) ≠ 0 →
        0 < u (axisDir k n) * u (Fin.last (k + n))) ↔
        0 < deriv (fun Y ↦ foldValue τ (Y, s)) (y (axisDir k n))) := fun y hy ↦ by
    obtain ⟨hy₀, hyb⟩ : ((0 : Fin 0 → ℝ), y, s) ∈ σ.toPBordSimplex.M ∩ _ := hM ▸ hy.1
    obtain ⟨hall, u₁, hu₁, he₁⟩ := hc.exists_slope hn hy
    rw [show verticalCoords τ.M ((0 : Fin 0 → ℝ), y, s) =
      verticalCoords σ.toPBordSimplex.M ((0 : Fin 0 → ℝ), y, s) by
        rw [verticalCoords, verticalCoords, hM, verticalSpace_inter_box _ _ hyb],
      ← memberTangents_simplexMembers σ hy₀] at hall hu₁
    refine ⟨fun h ↦ ?_, fun h u hu hne ↦ ?_⟩
    · simpa [hall u₁ hu₁, he₁] using h u₁ hu₁ (by simp [he₁])
    · rw [hall u hu, ← mul_assoc]
      exact mul_pos (mul_self_pos.2 hne) h
  constructor
  · rintro ⟨⟨y, hy, huniq⟩, hrise⟩
    obtain ⟨hy', hyv⟩ := (hiff y).1 hy
    refine ⟨⟨y (axisDir k n), ⟨⟨y, hy'⟩, (hc.foldValue_eq_last hn hy').trans hyv⟩,
      fun Z ⟨⟨e, he⟩, hZ⟩ ↦ ?_⟩, fun Z ⟨e, he⟩ hZ ↦ ?_⟩
    all_goals obtain rfl : e (axisDir k n) = Z := he.2.2
    all_goals have hm := (hiff e).2 ⟨he, (hc.foldValue_eq_last hn he).symm.trans hZ⟩
    · rw [huniq e hm]
    · exact (hslope e he).1 (hrise e hm)
  · rintro ⟨⟨Z, ⟨⟨y, hy⟩, hZ⟩, huniq⟩, hrise⟩
    obtain rfl : y (axisDir k n) = Z := hy.2.2
    refine ⟨⟨y, (hiff y).2 ⟨hy, (hc.foldValue_eq_last hn hy).symm.trans hZ⟩, fun e he ↦ ?_⟩,
      fun e he ↦ ?_⟩
    all_goals obtain ⟨he', hev⟩ := (hiff e).1 he
    all_goals have hval := (hc.foldValue_eq_last hn he').trans hev
    · have hX := huniq _ ⟨⟨e, he'⟩, hval⟩
      exact hc.foldPoints_eq hn (z := (y (axisDir k n), s)) (hX ▸ he') hy
    · exact (hslope e he').2 (hrise _ ⟨e, he'⟩ hval)

end Family

end TangleGeneral.Higher
