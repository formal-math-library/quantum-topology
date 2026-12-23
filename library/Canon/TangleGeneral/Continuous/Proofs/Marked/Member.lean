import Canon.TangleGeneral.Continuous.Proofs.Member

/-!
# Members of continuous families of marked tangles

A condition on marked points is a predicate on a set of points, a point and a value, which only
depends on the set near the point and is kept by affine changes of time that carry the values
along.  A value is part of the label: marked members are members labelled in `X × V` over the
planes of `X`, and their families are the families of members with labels whose values meet the
condition at every point.  They pull back, glue along finite closed covers, select intervals, and
follow shrinkings and affine changes of time.

## Main definitions

* `TangleGeneral.Continuous.MarkCondition k n V`: local conditions on marked points.
* `TangleGeneral.Continuous.markProj π V`: the labels with values, over the planes.
* `TangleGeneral.Continuous.IsMarkedFamily G v`: the families of marked members.
* `TangleGeneral.Continuous.TangMember.markedAffineTime G a b`: an affine change of time.
-/

open Set Filter Canon.Bordism HigherBord HigherTangle
open CobordismLow (totalSet)
open TangleGeneral.Labels (PathSpace)
open scoped Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Continuous

variable {k n : ℕ} {V : Type} [TopologicalSpace V] {K K' : Fin (k + n) → ℕ} {P P' : Type}
  [TopologicalSpace P] [TopologicalSpace P'] {X : Type} [TopologicalSpace X] {π : C(X, Plane k n)}

/-- A condition on marked points of members, local and kept by affine changes of time. -/
structure MarkCondition (k n : ℕ) (V : Type) [TopologicalSpace V] where
  /-- The condition at a point of a set with a value. -/
  Good : Set (Canon.Bordism.Ambient (k + n)) → Canon.Bordism.Ambient (k + n) → V → Prop
  /-- The action of a change of scales on values. -/
  scale : (Fin (k + n) → ℝ) → V → V
  /-- The condition only depends on the set near the point. -/
  good_congr : ∀ {U U' e v}, (∀ᶠ y in 𝓝 e, y ∈ U ↔ y ∈ U') → Good U e v → Good U' e v
  /-- The trivial change of scales fixes every value. -/
  scale_one : ∀ v, scale 1 v = v
  /-- Values follow scales continuously where these do not vanish. -/
  continuous_scale : ∀ {Q : Type} [TopologicalSpace Q] {a : Q → Fin (k + n) → ℝ} {v : Q → V},
    Continuous a → (∀ q i, a q i ≠ 0) → Continuous v → Continuous fun q ↦ scale (a q) (v q)
  /-- Affine changes of time keep the condition. -/
  good_affine : ∀ {U e v} (a b : Fin (k + n) → ℝ), (∀ i, 0 < a i) → Good U e v →
    Good (affinePointTime a b '' U) (affinePointTime a b e) (scale a v)

/-- The labels with a value, over the planes. -/
abbrev markProj (π : C(X, Plane k n)) (V : Type) [TopologicalSpace V] : C(X × V, Plane k n) :=
  π.comp ContinuousMap.fst

/-- A label with its value changed. -/
def changeValue (f : V → V) (z : PathSpace (markProj π V)) : PathSpace (markProj π V) :=
  ⟨((z.1.1.1, f z.1.1.2), z.1.2), z.2⟩

/-- Marked members form a family when the members with labels do and the values meet the
condition at every point. -/
structure IsMarkedFamily (G : MarkCondition k n V) (v : P → TangMember (markProj π V) K) :
    Prop where
  isTangFamily : IsTangFamily v
  good : ∀ s e z, (v s).label e = some z → G.Good (v s).base.union e z.1.1.2

variable {G : MarkCondition k n V} {v : P → TangMember (markProj π V) K}

/-- Families of marked members pull back along continuous maps. -/
theorem IsMarkedFamily.comp (hv : IsMarkedFamily G v) (φ : C(P', P)) : IsMarkedFamily G (v ∘ φ) :=
  ⟨hv.isTangFamily.comp φ, fun s ↦ hv.good (φ s)⟩

/-- Being a family of marked members is local for finite closed covers. -/
theorem IsMarkedFamily.of_closedCover {ι : Type} [Finite ι]
    (C : ι → Set P) (hC : ∀ j, IsClosed (C j)) (hcov : ∀ x, ∃ j, x ∈ C j)
    (hv : ∀ j, IsMarkedFamily G fun x : C j ↦ v x) : IsMarkedFamily G v :=
  ⟨IsTangFamily.of_closedCover C hC hcov fun j ↦ (hv j).isTangFamily, fun s ↦ by
    obtain ⟨j, hj⟩ := hcov s
    exact (hv j).good ⟨s, hj⟩⟩

/-- A change of the intervals alone keeps families of marked members. -/
theorem IsMarkedFamily.congr_part (hv : IsMarkedFamily G v) {b : P → FamilyMember (k + n) 1 K}
    (hb : IsMemberFamily n b) (hpart : ∀ s, (b s).part = (v s).base.part) :
    IsMarkedFamily G fun s ↦ (⟨b s, (v s).label⟩ : TangMember (markProj π V) K) :=
  ⟨hv.isTangFamily.congr_part hb hpart, fun s e z h ↦ by
    change G.Good (b s).union e _
    rw [show (b s).union = (v s).base.union by simp only [FamilyMember.union, hpart]]
    exact hv.good s e z h⟩

/-- The part of a family of marked members in open sets keeps the condition. -/
theorem IsMarkedFamily.good_inter (hv : IsMarkedFamily G v) {s : P}
    {e : Canon.Bordism.Ambient (k + n)} {z : PathSpace (markProj π V)}
    {B : Set (Canon.Bordism.Ambient (k + n))} (hB : B ∈ 𝓝 e) (h : (v s).label e = some z) :
    G.Good ((v s).base.union ∩ B) e z.1.1.2 :=
  G.good_congr (by filter_upwards [hB] with y hy; exact ⟨fun h ↦ ⟨h, hy⟩, And.left⟩)
    (hv.good s e z h)

/-- Selection keeps families of marked members. -/
theorem IsMarkedFamily.restrict (hv : IsMarkedFamily G v)
    (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1)) :
    IsMarkedFamily G fun s ↦ (v s).restrict g := by
  refine ⟨hv.isTangFamily.restrict g, fun s e z h ↦ ?_⟩
  have he := mem_union_selectMember.1 ((hv.isTangFamily.restrict g).mem_union h)
  change G.Good (selectMember g (v s).base).union e _
  rw [show (selectMember g (v s).base).union = (v s).base.union ∩ selectedTimes g (v s).base from
    Set.ext fun _ ↦ mem_union_selectMember]
  exact hv.good_inter (selectedTimes_mem_nhds g he.2)
    ((TangMember.label_restrict_of_mem g _ he.2).symm.trans h)

/-- An affine change of time of a marked member moves the values by the scales. -/
def TangMember.markedAffineTime (G : MarkCondition k n V) (a b : Fin (k + n) → ℝ)
    (μ : TangMember (markProj π V) K) : TangMember (markProj π V) K :=
  ⟨μ.base.affineTime a b, fun e ↦ ((μ.affineTime a b).label e).map (changeValue (G.scale a))⟩

/-- The identical change of time. -/
theorem TangMember.markedAffineTime_one (G : MarkCondition k n V)
    (μ : TangMember (markProj π V) K) : μ.markedAffineTime G 1 0 = μ := by
  have hf : changeValue (π := π) (G.scale 1) = id := funext fun z ↦
    Subtype.ext (Prod.ext (Prod.ext rfl (G.scale_one _)) rfl)
  refine TangMember.ext μ.base.affineTime_one (funext fun e ↦ ?_)
  simp only [TangMember.markedAffineTime, μ.affineTime_one, hf, Option.map_id_fun, id_eq]

/-- Affine changes of time keep families of marked members. -/
theorem IsMarkedFamily.affineTime (hv : IsMarkedFamily G v)
    (a b : C(P, Fin (k + n) → ℝ)) (ha : ∀ s i, 0 < a s i) :
    IsMarkedFamily G fun s ↦ (v s).markedAffineTime G (a s) (b s) := by
  have hv' := hv.isTangFamily.affineTime a b ha
  obtain ⟨w, hw, hwv⟩ := hv'.exists_label
  refine ⟨⟨hv'.isMemberFamily, hv'.fst_eq_zero, fun s e he ↦ ?_,
    ⟨fun p ↦ changeValue (G.scale (a p.1.2)) (w p), ?_, fun p ↦ ⟨?_, (hwv p).2⟩⟩⟩,
    fun s e z h ↦ ?_⟩
  · exact congrArg (Option.map _) (hv'.label_eq_none s e he)
  · exact (((continuous_fst.comp (continuous_fst.comp (continuous_subtype_val.comp hw))).prodMk
      (G.continuous_scale (a.continuous.comp (continuous_snd.comp continuous_subtype_val))
        (fun p i ↦ (ha p.1.2 i).ne')
        (continuous_snd.comp (continuous_fst.comp (continuous_subtype_val.comp hw))))).prodMk
      (continuous_snd.comp (continuous_subtype_val.comp hw))).subtype_mk _
  · exact congrArg (Option.map (changeValue (G.scale (a p.1.2)))) (hwv p).1
  · obtain ⟨z', h', rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨z₀, h₀, rfl⟩ := Option.map_eq_some_iff.1 h'
    have he : affinePointTime (a s) (b s) (affinePointTime (a s)⁻¹ (-(b s / a s)) e) = e :=
      Prod.ext rfl (funext fun i ↦ by
        simp only [affinePointTime, Pi.inv_apply, Pi.neg_apply, Pi.div_apply]
        field_simp [(ha s i).ne']
        ring)
    change G.Good ((v s).base.affineTime (a s) (b s)).union e (G.scale (a s) z₀.1.1.2)
    rw [show ((v s).base.affineTime (a s) (b s)).union =
      affinePointTime (a s) (b s) '' (v s).base.union by
        simp [FamilyMember.union, FamilyMember.affineTime, image_iUnion]]
    exact he ▸ G.good_affine (a s) (b s) (ha s) (hv.good s _ z₀ h₀)

end TangleGeneral.Continuous
