import Canon.Topology.Covering.Galois
import Canon.Lemmas.Covering.UniversalCoverPaths
import Canon.Lemmas.Covering.SemilocalBridge
import Canon.Lemmas.Covering.PuncturedPlane
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Instances.ZMultiples
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Algebra.Module.PUnit
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.NumberTheory.Real.Irrational

open Topology Set

noncomputable section

namespace CoveringGalois.Sanity

abbrev circleCover : ℝ → AddCircle (1 : ℝ) := (↑)

theorem circleCov : IsCoveringMap circleCover :=
  AddCircle.isCoveringMap_coe 1

def circleLoop : Path (0 : AddCircle (1 : ℝ)) 0 where
  toFun t := ((t : ℝ) : AddCircle (1 : ℝ))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

theorem monodromyAction_op {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
    (cov : IsCoveringMap p) (x : X) (g : FundamentalGroup X x) :
    cov.monodromyAction x (MulOpposite.op g) = (cov.monodromyPerm x g)⁻¹ :=
  rfl

theorem monodromyAction_circleLoop (e : circleCover ⁻¹' {0}) :
    (circleCov.monodromyAction 0 (FundamentalGroup.Concat.mk circleLoop) e : ℝ) = e - 1 := by
  have he : e.1 - 1 ∈ circleCover ⁻¹' {0} := by
    have h := e.2
    simp only [mem_preimage, mem_singleton_iff, circleCover] at h ⊢
    rw [AddCircle.coe_sub, h, AddCircle.coe_period, sub_zero]
  suffices h : circleCov.monodromyAction 0 (FundamentalGroup.Concat.mk circleLoop) e =
      ⟨e - 1, he⟩ from congrArg Subtype.val h
  show (circleCov.monodromyPerm 0 _)⁻¹ e = _
  rw [Equiv.Perm.inv_eq_iff_eq]
  symm
  apply Subtype.ext
  show circleCov.liftPath circleLoop.toContinuousMap (e.1 - 1) _ 1 = e.1
  rw [← (circleCov.eq_liftPath_iff' (Γ := ⟨fun t => e.1 - 1 + t, by fun_prop⟩)
    (circleLoop.source.trans he.symm)).mpr ⟨?_, ?_⟩]
  · simp
  · funext t
    have h := he
    simp only [mem_preimage, mem_singleton_iff, circleCover] at h
    simp [circleLoop, circleCover, h]
  · simp

theorem monodromyAction_of_injective {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {p : E → X} (cov : IsCoveringMap p) (hp : Function.Injective p) (x : X)
    (g : FundamentalGroup.Concat X x) : cov.monodromyAction x g = 1 := by
  have : Subsingleton (p ⁻¹' {x}) := ⟨fun a b => Subtype.ext (hp (a.2.trans b.2.symm))⟩
  exact Equiv.ext fun _ => Subsingleton.elim _ _

theorem monodromyAction_mk_apply {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {p : E → X} (cov : IsCoveringMap p) {x : X} (γ : Path x x) (Γ : C(unitInterval, E))
    (hΓ : p ∘ Γ = γ) (e : p ⁻¹' {x}) (he : Γ 1 = e) :
    (cov.monodromyAction x (FundamentalGroup.Concat.mk γ) e : E) = Γ 0 := by
  have h0 : Γ 0 ∈ p ⁻¹' {x} := by
    simp only [mem_preimage, mem_singleton_iff]
    exact (congrFun hΓ 0).trans γ.source
  suffices h : cov.monodromyAction x (FundamentalGroup.Concat.mk γ) e = ⟨Γ 0, h0⟩ from
    congrArg Subtype.val h
  show (cov.monodromyPerm x _)⁻¹ e = _
  rw [Equiv.Perm.inv_eq_iff_eq]
  symm
  apply Subtype.ext
  show cov.liftPath γ.toContinuousMap (Γ 0) _ 1 = e.1
  rw [← (cov.eq_liftPath_iff' (Γ := Γ) _).mpr ⟨hΓ, rfl⟩, he]

theorem isCoveringMap_fst (X D : Type*) [TopologicalSpace X] [TopologicalSpace D]
    [DiscreteTopology D] : IsCoveringMap (Prod.fst : X × D → X) :=
  IsCoveringMap.mk _ (fun _ => D)
    (fun _ => { toOpenPartialHomeomorph := (Homeomorph.refl (X × D)).toOpenPartialHomeomorph
                baseSet := univ
                open_baseSet := isOpen_univ
                source_eq := by simp
                target_eq := by simp
                proj_toFun := fun _ _ => rfl })
    (fun _ => mem_univ _)

theorem monodromyAction_fst {X D : Type*} [TopologicalSpace X] [TopologicalSpace D]
    [DiscreteTopology D] (x : X) :
    (isCoveringMap_fst X D).monodromyAction x = 1 := by
  ext g e : 2
  obtain ⟨γ, rfl⟩ : ∃ γ : Path x x, FundamentalGroup.Concat.mk γ = g := by
    induction g using MulOpposite.rec' with | _ q => ?_
    induction q using Quotient.inductionOn with | _ γ => exact ⟨γ, rfl⟩
  have he : (e : X × D).1 = x := e.2
  apply Subtype.ext
  refine (monodromyAction_mk_apply _ γ ⟨fun t => (γ t, (e : X × D).2), by fun_prop⟩ rfl e
    (Prod.ext (γ.target.trans he.symm) rfl)).trans ?_
  exact Prod.ext (γ.source.trans he.symm) rfl

theorem isUniversalCoveringMap_circleCover : IsUniversalCoveringMap circleCover where
  pathConnectedSpace := QuotientAddGroup.mk_surjective.pathConnectedSpace circleCov.continuous
  locallyPathConnectedSpace :=
    (circleCov.isQuotientMap QuotientAddGroup.mk_surjective).locallyPathConnectedSpace
  isCoveringMap := circleCov
  simplyConnectedSpace := inferInstance

theorem not_isUniversalCoveringMap_bool : ¬ IsUniversalCoveringMap (fun _ : Bool => ()) := by
  rintro ⟨-, -, -, h⟩
  have : PreconnectedSpace Bool := inferInstance
  have hs : (univ : Set Bool).Subsingleton :=
    (isPreconnected_univ (α := Bool)).subsingleton
  exact Bool.false_ne_true (hs (mem_univ _) (mem_univ _))

theorem not_isUniversalCoveringMap_unit_bool :
    IsCoveringMap (fun _ : Unit => true) ∧ SimplyConnectedSpace Unit ∧
      ¬ IsUniversalCoveringMap (fun _ : Unit => true) := by
  refine ⟨IsCoveringMap.of_discreteTopology _, inferInstance, ?_⟩
  rintro ⟨h, -, -, -⟩
  have : PreconnectedSpace Bool := inferInstance
  have hs : (univ : Set Bool).Subsingleton :=
    (isPreconnected_univ (α := Bool)).subsingleton
  exact Bool.false_ne_true (hs (mem_univ _) (mem_univ _))

theorem not_isUniversalCoveringMap_fst_real :
    ¬ IsUniversalCoveringMap (Prod.fst : ℝ × ℝ → ℝ) := by
  intro h
  have hd : DiscreteTopology ((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' {0}) := (h.isCoveringMap 0).1
  let f : ℝ → (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' {0} := fun t => ⟨(0, t), rfl⟩
  have hf : Continuous f := (continuous_const.prodMk continuous_id).subtype_mk _
  have hpre : f ⁻¹' {f 0} = {0} := by
    ext t
    show f t = f 0 ↔ t = 0
    refine ⟨fun ht => congrArg (fun z : (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' {0} => (z : ℝ × ℝ).2) ht, ?_⟩
    rintro rfl
    rfl
  exact not_isOpen_singleton (0 : ℝ) (hpre ▸ (isOpen_discrete _).preimage hf)

abbrev RatCone : Type :=
  {p : ℝ × ℝ // ∃ s ∈ Icc (0 : ℝ) 1, ∃ q : ℚ, p = (s * q, 1 - s)}

theorem not_isUniversalCoveringMap_id_ratCone :
    ¬ IsUniversalCoveringMap
      (id : {p : ℝ × ℝ // ∃ s ∈ Icc (0 : ℝ) 1, ∃ q : ℚ, p = (s * q, 1 - s)} →
        {p : ℝ × ℝ // ∃ s ∈ Icc (0 : ℝ) 1, ∃ q : ℚ, p = (s * q, 1 - s)}) := by
  intro h
  have : LocallyPathConnectedSpace RatCone := h.locallyPathConnectedSpace
  let P0 : RatCone := ⟨(0, 0), 1, ⟨zero_le_one, le_rfl⟩, 0, by simp⟩
  let N : Set RatCone := {b | b.1.2 < 1 / 2}
  have hN : N ∈ 𝓝 P0 :=
    (isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const).mem_nhds
      (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (pathComponentIn_mem_nhds hN)
  obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn hε
  let Pq : RatCone := ⟨((q : ℝ), 0), 1, ⟨zero_le_one, le_rfl⟩, q, by simp⟩
  have hPq : Pq ∈ Metric.ball P0 ε := by
    rw [Metric.mem_ball, Subtype.dist_eq, Prod.dist_eq]
    show max (dist (q : ℝ) 0) (dist (0 : ℝ) 0) < ε
    rw [Real.dist_eq, Real.dist_eq, sub_zero, sub_self, abs_zero, abs_of_pos hq0,
      max_eq_left hq0.le]
    exact hqε
  obtain ⟨γ, hγ⟩ := hball hPq
  have hlow : ∀ t, (γ t).1.2 < 1 / 2 := hγ
  let g : unitInterval → ℝ := fun t => (γ t).1.1 / (1 - (γ t).1.2)
  have hg : Continuous g := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun t => ?_
    linarith [hlow t]
  have hrat : ∀ t, ∃ r : ℚ, g t = r := by
    intro t
    obtain ⟨s, -, r, hr⟩ := (γ t).2
    have h2 := hlow t
    rw [hr] at h2
    have hs : s ≠ 0 := by
      intro hs
      simp only [hs] at h2
      norm_num at h2
    refine ⟨r, ?_⟩
    simp only [g, hr, sub_sub_cancel]
    field_simp
  have hg0 : g 0 = 0 := by simp [g, P0]
  have hg1 : g 1 = q := by simp [g, Pq]
  obtain ⟨r, hr, hr0, hrq⟩ := exists_irrational_btwn hq0
  obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 hg (by rw [hg0, hg1]; exact ⟨hr0.le, hrq.le⟩)
  obtain ⟨r', hr'⟩ := hrat t
  exact hr ⟨r', by rw [← hr', ht]⟩

theorem proj_mk {X : Type*} [TopologicalSpace X] {x₀ y : X} (c : Path.Homotopic.Quotient x₀ y) :
    UniversalCover.proj (⟨y, c⟩ : UniversalCover X x₀) = y ∧
      UniversalCover.proj (UniversalCover.basepoint x₀) = x₀ :=
  ⟨rfl, rfl⟩

theorem bijective_proj_real :
    Function.Bijective (UniversalCover.proj (X := ℝ) (x₀ := 0)) := by
  refine ⟨?_, fun y => ⟨⟨y, Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath 0 y)⟩, rfl⟩⟩
  rintro ⟨y, c⟩ ⟨y', c'⟩ (h : y = y')
  subst h
  rw [Subsingleton.elim c c']

theorem not_injective_proj_addCircle :
    ¬ Function.Injective (UniversalCover.proj (X := AddCircle (1 : ℝ)) (x₀ := 0)) := by
  intro h
  have hne : FundamentalGroup.Concat.mk circleLoop ≠ 1 := by
    intro h1
    have h2 := monodromyAction_circleLoop ⟨0, by simp [circleCover]⟩
    rw [h1, map_one] at h2
    norm_num at h2
  have h3 : (⟨0, Path.Homotopic.Quotient.mk circleLoop⟩ :
      Σ y : AddCircle (1 : ℝ), Path.Homotopic.Quotient 0 y) =
        ⟨0, Path.Homotopic.Quotient.refl 0⟩ :=
    h (a₁ := ⟨0, Path.Homotopic.Quotient.mk circleLoop⟩) (a₂ := UniversalCover.basepoint 0) rfl
  have h4 : Path.Homotopic.Quotient.mk circleLoop = Path.Homotopic.Quotient.refl 0 :=
    eq_of_heq (Sigma.mk.inj_iff.mp h3).2
  apply hne
  show MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk circleLoop)) =
    MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl _)))
  rw [h4]
  rfl

theorem mem_basicSet_and_isOpen {X : Type*} [TopologicalSpace X] {x₀ y : X} {U : Set X}
    (hU : UniversalCover.IsBasicOpen X U) (hy : y ∈ U) (c : Path.Homotopic.Quotient x₀ y) :
    (⟨y, c⟩ : UniversalCover X x₀) ∈ UniversalCover.basicSet U c ∧
      IsOpen (UniversalCover.basicSet U c) := by
  refine ⟨⟨Path.refl y, fun _ => hy, ?_⟩, TopologicalSpace.isOpen_generateFrom_of_mem
    ⟨U, y, c, hU, hy, rfl⟩⟩
  exact (Path.Homotopic.Quotient.trans_refl c).symm

theorem isBasicOpen_univ_real : UniversalCover.IsBasicOpen ℝ univ :=
  ⟨isOpen_univ, isPathConnected_univ, fun _ _ =>
    MonoidHom.ext fun _ => MulOpposite.unop_injective (Subsingleton.elim _ _)⟩

theorem not_mem_basicSet_Ioo_real (c : Path.Homotopic.Quotient (0 : ℝ) (1 / 2))
    (d : Path.Homotopic.Quotient (0 : ℝ) 2) :
    (⟨2, d⟩ : UniversalCover ℝ 0) ∉ UniversalCover.basicSet (Ioo 0 1) c := by
  rintro ⟨η, hη, -⟩
  have h2 : (2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by
    have := hη 1
    rwa [η.target] at this
  exact absurd h2.2 (by norm_num)

theorem not_isBasicOpen_Icc_real : ¬ UniversalCover.IsBasicOpen ℝ (Icc 0 1) := by
  rintro ⟨ho, -, -⟩
  rcases isClopen_iff.mp ⟨isClosed_Icc, ho⟩ with h | h
  · have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    rw [h] at h0
    exact h0
  · have h2 : (2 : ℝ) ∈ Icc (0 : ℝ) 1 := h ▸ mem_univ _
    exact absurd h2.2 (by norm_num)

theorem not_isBasicOpen_union_real : ¬ UniversalCover.IsBasicOpen ℝ (Ioo 0 1 ∪ Ioo 2 3) := by
  rintro ⟨-, hpc, -⟩
  have hoc := isPreconnected_iff_ordConnected.mp hpc.isConnected.isPreconnected
  have h := hoc.out (show (1 / 2 : ℝ) ∈ Ioo 0 1 ∪ Ioo 2 3 from Or.inl ⟨by norm_num, by norm_num⟩)
    (show (5 / 2 : ℝ) ∈ Ioo 0 1 ∪ Ioo 2 3 from Or.inr ⟨by norm_num, by norm_num⟩)
    (show (3 / 2 : ℝ) ∈ Icc (1 / 2) (5 / 2) from ⟨by norm_num, by norm_num⟩)
  rcases h with ⟨-, h⟩ | ⟨h, -⟩ <;> norm_num at h

theorem not_isBasicOpen_univ_addCircle :
    ¬ UniversalCover.IsBasicOpen (AddCircle (1 : ℝ)) univ := by
  rintro ⟨-, -, h⟩
  have hne : FundamentalGroup.Concat.mk circleLoop ≠ 1 := by
    intro h1
    have h2 := monodromyAction_circleLoop ⟨0, by simp [circleCover]⟩
    rw [h1, map_one] at h2
    norm_num at h2
  let γ' : Path (⟨0, mem_univ _⟩ : (univ : Set (AddCircle (1 : ℝ)))) ⟨0, mem_univ _⟩ :=
    { toFun := fun t => ⟨circleLoop t, mem_univ _⟩
      continuous_toFun := circleLoop.continuous.subtype_mk _
      source' := Subtype.ext circleLoop.source
      target' := Subtype.ext circleLoop.target }
  have h1 := congrArg (fun φ => φ (FundamentalGroup.Concat.mk γ')) (h 0 (mem_univ _))
  simp only [MonoidHom.one_apply] at h1
  have h3 : FundamentalGroup.Concat.map
      (⟨Subtype.val, continuous_subtype_val⟩ :
        C((univ : Set (AddCircle (1 : ℝ))), AddCircle (1 : ℝ)))
      (x := ⟨0, mem_univ _⟩) rfl (FundamentalGroup.Concat.mk γ') =
        FundamentalGroup.Concat.mk circleLoop := by
    show MulOpposite.op (FundamentalGroup.mapOfEq _ rfl
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ'))) = _
    rw [FundamentalGroup.mapOfEq_apply]
    rfl
  exact hne (h3.symm.trans h1)

theorem not_isOpen_singleton_basepoint_real :
    ¬ IsOpen ({UniversalCover.basepoint (0 : ℝ)} : Set (UniversalCover ℝ (0 : ℝ))) := by
  intro h
  have hle : TopologicalSpace.induced (UniversalCover.proj (X := ℝ) (x₀ := 0)) inferInstance ≤
      (inferInstance : TopologicalSpace (UniversalCover ℝ (0 : ℝ))) := by
    refine TopologicalSpace.le_generateFrom_iff_subset_isOpen.mpr ?_
    rintro _ ⟨U, y, c, hU, hy, rfl⟩
    refine isOpen_induced_iff.mpr ⟨U, hU.1, Set.ext fun z => ⟨fun hz => ?_, ?_⟩⟩
    · have hj := hU.2.1.joinedIn y hy z.1 hz
      exact ⟨hj.somePath, hj.somePath_mem, Subsingleton.elim _ _⟩
    · rintro ⟨η, hη, -⟩
      have h1 := hη 1
      rwa [η.target] at h1
  obtain ⟨V, hV, hpre⟩ := isOpen_induced_iff.mp (hle _ h)
  have h0 : UniversalCover.basepoint (0 : ℝ) ∈ UniversalCover.proj ⁻¹' V := by
    rw [hpre]
    exact mem_singleton _
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV 0 h0
  have hmem : ε / 2 ∈ V := hball (Metric.mem_ball.mpr (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε))
  have hz : (⟨ε / 2, Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath 0 (ε / 2))⟩ :
      UniversalCover ℝ 0) ∈ UniversalCover.proj ⁻¹' V := hmem
  rw [hpre] at hz
  exact (half_pos hε).ne' (congrArg UniversalCover.proj (mem_singleton_iff.mp hz))

theorem actionCover_proj_mk {X : Type*} [TopologicalSpace X] {x₀ : X} {F : Type*}
    [MulAction (FundamentalGroup.Concat X x₀) F] (z : UniversalCover X x₀) (f : F)
    (g : FundamentalGroup.Concat X x₀) :
    ActionCover.proj (Quot.mk (ActionCover.Rel X x₀ F) (z, f)) = z.1 ∧
      Quot.mk (ActionCover.Rel X x₀ F) (z, f) =
        Quot.mk _ (UniversalCover.loopTrans g z, g • f) :=
  ⟨rfl, Quot.sound ⟨g, rfl⟩⟩

theorem isEmpty_actionCover_empty {X : Type*} [TopologicalSpace X] {x₀ : X} {F : Type*}
    [MulAction (FundamentalGroup.Concat X x₀) F] [IsEmpty F] :
    IsEmpty (ActionCover X x₀ F) :=
  ⟨Quot.ind (β := fun _ => False) fun a => (IsEmpty.false a.2).elim⟩

theorem injective_actionCover_proj_punit {X : Type*} [TopologicalSpace X] {x₀ : X} :
    Function.Injective (ActionCover.proj (X := X) (x₀ := x₀) (F := PUnit)) := by
  rintro ⟨⟨y, c⟩, u⟩ ⟨⟨y', c'⟩, u'⟩ (h : y = y')
  subst h
  refine Quot.sound ⟨MulOpposite.op (FundamentalGroup.fromPath (c'.trans c.symm)), ?_⟩
  show ((⟨y, c'⟩, u') : UniversalCover X x₀ × PUnit) = (⟨y, (c'.trans c.symm).trans c⟩, _)
  rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]

theorem loopTrans_mk {X : Type} [TopologicalSpace X] {x₀ y : X}
    (l : Path x₀ x₀) (γ : Path x₀ y) :
    UniversalCover.loopTrans
      (MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) :
        FundamentalGroup.Concat X x₀)
      (⟨y, Path.Homotopic.Quotient.mk γ⟩ : UniversalCover X x₀)
      = ⟨y, Path.Homotopic.Quotient.mk (l.trans γ)⟩ :=
  rfl

theorem actionCover_isOpen_sheet_bool :
    (letI : MulAction (FundamentalGroup.Concat PUnit.{1} PUnit.unit) Bool :=
      { smul := fun _ b => b, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
    IsOpen ({Quot.mk _ (UniversalCover.basepoint PUnit.unit, true)} :
      Set (ActionCover PUnit.{1} PUnit.unit Bool))) := by
  let : MulAction (FundamentalGroup.Concat PUnit.{1} PUnit.unit) Bool :=
    { smul := fun _ b => b, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have hinv : ∀ a b, Relation.EqvGen (ActionCover.Rel PUnit.{1} PUnit.unit Bool) a b →
      a.2 = b.2 := by
    intro a b hab
    induction hab with
    | rel x y hxy =>
      obtain ⟨k, rfl⟩ := hxy
      rfl
    | refl => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y w _ _ ih1 ih2 => exact ih1.trans ih2
  have hpre : Quot.mk (ActionCover.Rel PUnit.{1} PUnit.unit Bool) ⁻¹'
      {Quot.mk _ (UniversalCover.basepoint PUnit.unit, true)} = univ ×ˢ {true} := by
    ext ⟨⟨y, c⟩, b⟩
    constructor
    · intro hb
      exact ⟨mem_univ _, hinv _ _ (Quot.eqvGen_exact hb)⟩
    · rintro ⟨-, hb⟩
      rw [mem_singleton_iff] at hb
      subst hb
      induction c using Quotient.inductionOn with
      | _ p =>
        have hp : p = Path.refl PUnit.unit := Path.ext (funext fun _ => rfl)
        subst hp
        rfl
  let : TopologicalSpace Bool := ⊥
  have : DiscreteTopology Bool := ⟨rfl⟩
  have hopen : IsOpen (univ ×ˢ ({true} : Set Bool) :
      Set (UniversalCover PUnit.{1} PUnit.unit × Bool)) :=
    isOpen_univ.prod (isOpen_discrete _)
  rw [← hpre] at hopen
  exact isOpen_coinduced.mpr hopen

end CoveringGalois.Sanity

open Topology Set Real

noncomputable section

namespace CoveringGaloisModels

abbrev expCover : ℝ → Circle := fun t => Circle.exp (2 * π * t)

abbrev sqCover : Circle → Circle := fun z => z ^ 2

theorem expCover_isCoveringMap : IsCoveringMap expCover :=
  Circle.isCoveringMap_exp.comp_homeomorph (Homeomorph.mulLeft₀ (2 * π) (by positivity))

theorem expCover_zero : expCover 0 = 1 := by simp [expCover]

theorem expCover_one : expCover 1 = 1 := by simp [expCover]

attribute [local simp] expCover_zero expCover_one

def circleLoop : Path (1 : Circle) 1 where
  toFun t := expCover t
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

theorem t_expCover : IsUniversalCoveringMap expCover where
  pathConnectedSpace := Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  locallyPathConnectedSpace :=
    (Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).locallyPathConnectedSpace
  isCoveringMap := expCover_isCoveringMap
  simplyConnectedSpace := inferInstance

theorem t_sep_fibre : expCover ⁻¹' {1} = range (Int.cast : ℤ → ℝ) := by
  ext t
  simp only [mem_preimage, mem_singleton_iff, mem_range, expCover, Circle.exp_eq_one]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, by nlinarith [pi_pos]⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, by ring⟩

theorem t_sep_monodromy_apply (e : expCover ⁻¹' {1}) :
    (expCover_isCoveringMap.monodromyAction 1 (FundamentalGroup.Concat.mk circleLoop) e : ℝ) =
      e - 1 := by
  obtain ⟨n, hn⟩ : (e : ℝ) ∈ range (Int.cast : ℤ → ℝ) := t_sep_fibre ▸ e.2
  have he : Circle.exp (2 * π * ((e : ℝ) - 1)) = 1 := by
    have h : ((n - 1 : ℤ) : ℝ) ∈ expCover ⁻¹' {1} := t_sep_fibre ▸ ⟨n - 1, rfl⟩
    push_cast at h
    rw [hn] at h
    exact h
  have := CoveringGalois.Sanity.monodromyAction_mk_apply expCover_isCoveringMap circleLoop
    ⟨fun s => (e : ℝ) - 1 + s, by fun_prop⟩ (by
      funext s
      show Circle.exp (2 * π * ((e : ℝ) - 1 + s)) = Circle.exp (2 * π * s)
      rw [mul_add, Circle.exp_add, he, one_mul]) e (by simp)
  simpa using this

theorem t_sep_monodromy :
    (expCover_isCoveringMap.monodromyAction 1 (FundamentalGroup.Concat.mk circleLoop)
      ⟨1, by simp⟩ : ℝ) = 0 := by
  simpa using t_sep_monodromy_apply ⟨1, by simp⟩

theorem t_sep_not_simplyConnected : ¬ SimplyConnectedSpace Circle := by
  intro h
  have h1 : FundamentalGroup.Concat.mk circleLoop = 1 := Subsingleton.elim _ _
  have := t_sep_monodromy
  rw [h1, map_one] at this
  simp at this

theorem t_sep_sqCover_isCoveringMap : IsCoveringMap sqCover :=
  (Circle.isQuotientCoveringMap_npow 2).isCoveringMap

theorem t_sep_not_sqCover : ¬ IsUniversalCoveringMap sqCover :=
  fun h => t_sep_not_simplyConnected h.simplyConnectedSpace

theorem t_sep_not_injective : ¬ Function.Injective expCover := fun h =>
  zero_ne_one (h (by simp))

theorem exp_pi_ne_one : Circle.exp π ≠ 1 := by
  intro h
  have := Circle.arg_exp (x := π) (by linarith [pi_pos]) le_rfl
  rw [h, Circle.coe_one, Complex.arg_one] at this
  exact pi_ne_zero this.symm

theorem t_sep_sqCover_two_sheets : sqCover 1 = 1 ∧ sqCover (Circle.exp π) = 1 ∧
    Circle.exp π ≠ 1 := by
  refine ⟨by simp, ?_, exp_pi_ne_one⟩
  simp only [sqCover, pow_two, ← Circle.exp_add]
  rw [← two_mul, Circle.exp_two_pi]

theorem t_sep_sqCover_fibre : sqCover ⁻¹' {1} = {1, Circle.exp π} := by
  ext z
  simp only [mem_preimage, mem_singleton_iff, mem_insert_iff, sqCover, Circle.ext_iff,
    Circle.coe_pow, Circle.coe_one, Circle.coe_exp, Complex.exp_pi_mul_I]
  exact sq_eq_one_iff

abbrev halfExp : ℝ → Circle := fun t => Circle.exp (π * t)

theorem t_sep_factor : IsCoveringMap halfExp ∧ sqCover ∘ halfExp = expCover := by
  refine ⟨Circle.isCoveringMap_exp.comp_homeomorph (Homeomorph.mulLeft₀ π pi_ne_zero), ?_⟩
  funext t
  simp only [Function.comp_apply, sqCover, halfExp, expCover, pow_two, ← Circle.exp_add]
  ring_nf

theorem t_sep_sqCover_monodromy :
    (t_sep_sqCover_isCoveringMap.monodromyAction 1 (FundamentalGroup.Concat.mk circleLoop)
      ⟨Circle.exp π, t_sep_sqCover_two_sheets.2.1⟩ : Circle) = 1 := by
  have := CoveringGaloisModels.t_sep_factor.2
  refine (CoveringGalois.Sanity.monodromyAction_mk_apply t_sep_sqCover_isCoveringMap circleLoop
    ⟨fun s => halfExp s, by fun_prop⟩ ?_ _ (by simp [halfExp])).trans (by simp [halfExp])
  funext s
  exact congrFun this s

theorem t_sep_sqCover_monodromy_one :
    (t_sep_sqCover_isCoveringMap.monodromyAction 1 (FundamentalGroup.Concat.mk circleLoop)
      ⟨1, by simp⟩ : Circle) = Circle.exp π := by
  refine (CoveringGalois.Sanity.monodromyAction_mk_apply t_sep_sqCover_isCoveringMap circleLoop
    ⟨fun s => Circle.exp (π * ((s : ℝ) + 1)), by fun_prop⟩ ?_ _ ?_).trans (by simp)
  · funext s
    show Circle.exp (π * ((s : ℝ) + 1)) ^ 2 = Circle.exp (2 * π * s)
    rw [pow_two, ← Circle.exp_add, show π * ((s : ℝ) + 1) + π * ((s : ℝ) + 1) =
      2 * π * s + 2 * π by ring, Circle.exp_add, Circle.exp_two_pi, mul_one]
  · show Circle.exp (π * (1 + 1)) = 1
    rw [show π * (1 + 1) = 2 * π by ring, Circle.exp_two_pi]

theorem locallyPathConnectedSpace_of_isLocalHomeomorph {E X : Type*} [TopologicalSpace E]
    [TopologicalSpace X] [LocallyPathConnectedSpace X] {p : E → X} (hp : IsLocalHomeomorph p) :
    LocallyPathConnectedSpace E := by
  rw [locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds]
  intro x u hu hxu
  obtain ⟨φ, hxφ, rfl⟩ := hp x
  have hV : φ '' (u ∩ φ.source) ∈ 𝓝 (φ x) :=
    φ.image_mem_nhds hxφ (Filter.inter_mem (hu.mem_nhds hxu) (φ.open_source.mem_nhds hxφ))
  have hW := pathComponentIn_mem_nhds hV
  have hS := φ.symm.image_mem_nhds (φ.map_source hxφ) hW
  rw [φ.left_inv hxφ] at hS
  refine Filter.mem_of_superset hS ?_
  rintro _ ⟨y, hy, rfl⟩
  have hsub : φ '' (u ∩ φ.source) ⊆ φ.target := by
    rintro _ ⟨z, hz, rfl⟩; exact φ.map_source hz.2
  have hj := (show JoinedIn _ _ _ from hy).map_continuousOn (φ.symm.continuousOn.mono hsub)
  rw [φ.left_inv hxφ] at hj
  refine hj.mono ?_
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  rw [φ.left_inv hz.2]; exact hz.1

theorem t_first_unique {E' : Type*} [TopologicalSpace E'] (p' : E' → Circle)
    (hp' : IsUniversalCoveringMap p') : ∃ h : ℝ ≃ₜ E', p' ∘ h = expCover := by
  have cov' := hp'.isCoveringMap
  have := hp'.simplyConnectedSpace
  have := hp'.locallyPathConnectedSpace
  have := locallyPathConnectedSpace_of_isLocalHomeomorph cov'.isLocalHomeomorph
  obtain ⟨e₀⟩ : Nonempty E' := inferInstance
  obtain ⟨s, hs⟩ := Circle.exp_surjective (p' e₀)
  have ht : expCover (s / (2 * π)) = p' e₀ := by
    rw [← hs]; show Circle.exp (2 * π * (s / (2 * π))) = _
    rw [mul_div_cancel₀ s (by positivity)]
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := cov'.existsUnique_continuousMap_lifts
    ⟨expCover, expCover_isCoveringMap.continuous⟩ (s / (2 * π)) e₀ ht.symm
  obtain ⟨G, ⟨hG0, hG⟩, -⟩ := expCover_isCoveringMap.existsUnique_continuousMap_lifts
    ⟨p', cov'.continuous⟩ e₀ (s / (2 * π)) ht
  have hGF : G ∘ F = id := expCover_isCoveringMap.eq_of_comp_eq (G.comp F).continuous
    continuous_id (by
      funext t
      have h1 := congrFun hG (F t)
      have h2 := congrFun hF t
      simp only [Function.comp_apply, ContinuousMap.coe_mk] at h1 h2 ⊢
      rw [h1, h2]; rfl) (s / (2 * π)) (by simp [hF0, hG0])
  have hFG : F ∘ G = id := cov'.eq_of_comp_eq (F.comp G).continuous continuous_id (by
      funext e
      have h1 := congrFun hF (G e)
      have h2 := congrFun hG e
      simp only [Function.comp_apply, ContinuousMap.coe_mk] at h1 h2 ⊢
      rw [h1, h2]; rfl) e₀ (by simp [hF0, hG0])
  refine ⟨⟨⟨F, G, congrFun hGF, congrFun hFG⟩, F.continuous, G.continuous⟩, ?_⟩
  exact hF

theorem t_first_lift {E' : Type*} [TopologicalSpace E'] (p' : E' → Circle)
    (hp' : IsCoveringMap p') (e' : E') (he' : p' e' = 1) :
    ∃! F : C(ℝ, E'), F 0 = e' ∧ p' ∘ F = expCover :=
  hp'.existsUnique_continuousMap_lifts ⟨expCover, expCover_isCoveringMap.continuous⟩ 0 e'
    (by simp [he'])

theorem isCoveringMap_of_comp {A E X : Type*} [TopologicalSpace A] [TopologicalSpace E]
    [TopologicalSpace X] [LocallyConnectedSpace X] {p : E → X} {F : A → E}
    (hp : IsCoveringMap p) (hq : IsCoveringMap (p ∘ F)) (hF : Continuous F) :
    IsCoveringMap F := by
  intro e
  obtain ⟨hd₁, U₁, hxU₁, hU₁, hpU₁, H₁, hH₁⟩ := hp (p e)
  obtain ⟨hd₂, U₂, hxU₂, hU₂, hqU₂, H₂, hH₂⟩ := hq (p e)
  set U := connectedComponentIn (U₁ ∩ U₂) (p e)
  have hUo : IsOpen U := (hU₁.inter hU₂).connectedComponentIn
  have hxU : p e ∈ U := mem_connectedComponentIn ⟨hxU₁, hxU₂⟩
  have hUs : U ⊆ U₁ ∩ U₂ := connectedComponentIn_subset _ _
  have hUc : PreconnectedSpace U :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn
  let i₀ := (H₁ ⟨e, hxU₁⟩).2
  let g : U × ((p ∘ F) ⁻¹' {p e}) → A := fun z => (H₂.symm (⟨z.1, (hUs z.1.2).2⟩, z.2) : A)
  have hg : Continuous g := by
    refine continuous_subtype_val.comp (H₂.symm.continuous.comp ?_)
    exact (Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) _).prodMk
      continuous_snd
  have hpg : ∀ z, p (F (g z)) = z.1 := by
    intro z
    have := hH₂ (H₂.symm (⟨z.1, (hUs z.1.2).2⟩, z.2))
    rw [Homeomorph.apply_symm_apply] at this
    exact this.symm
  let c : U × ((p ∘ F) ⁻¹' {p e}) → p ⁻¹' {p e} := fun z =>
    (H₁ ⟨F (g z), by simp only [mem_preimage, hpg]; exact (hUs z.1.2).1⟩).2
  have hc : Continuous c :=
    continuous_snd.comp (H₁.continuous.comp ((hF.comp hg).subtype_mk _))
  have hconst : ∀ u j, c (u, j) = c (⟨p e, hxU⟩, j) := fun u j =>
    PreconnectedSpace.constant hUc (f := fun u => c (u, j))
      (hc.comp (continuous_id.prodMk continuous_const))
  let W : Set (p ⁻¹' U₁) := H₁ ⁻¹' ((Subtype.val ⁻¹' U) ×ˢ {i₀})
  have hW : IsOpen W :=
    ((hUo.preimage continuous_subtype_val).prod (isOpen_discrete _)).preimage H₁.continuous
  let V : Set E := Subtype.val '' W
  have hV : IsOpen V := hpU₁.isOpenMap_subtype_val W hW
  have hmemV : ∀ y (h : p y ∈ U₁), p y ∈ U → (H₁ ⟨y, h⟩).2 = i₀ → y ∈ V := by
    intro y h hyU hy
    refine ⟨⟨y, h⟩, ⟨?_, hy⟩, rfl⟩
    show ((H₁ ⟨y, h⟩).1 : X) ∈ U
    rw [hH₁ ⟨y, h⟩]; exact hyU
  have hVp : ∀ y ∈ V, p y ∈ U := by
    rintro _ ⟨w, hw, rfl⟩
    have := hw.1
    simp only [mem_preimage, hH₁] at this
    exact this
  have hVi : ∀ y (hy : y ∈ V), (H₁ ⟨y, (hUs (hVp y hy)).1⟩).2 = i₀ := by
    rintro _ ⟨w, hw, rfl⟩
    exact hw.2
  let J := {j : (p ∘ F) ⁻¹' {p e} // c (⟨p e, hxU⟩, j) = i₀}
  have hgH : ∀ (a : A) (ha : p (F a) ∈ U),
      g (⟨p (F a), ha⟩, (H₂ ⟨a, (hUs ha).2⟩).2) = a := by
    intro a ha
    have h1 : (H₂ ⟨a, (hUs ha).2⟩) = (⟨p (F a), (hUs ha).2⟩, (H₂ ⟨a, (hUs ha).2⟩).2) :=
      Prod.ext (Subtype.ext (hH₂ _)) rfl
    show ((H₂.symm _ : (p ∘ F) ⁻¹' U₂) : A) = a
    rw [← h1, Homeomorph.symm_apply_apply]
  have hJ : ∀ (a : A) (ha : F a ∈ V), c (⟨p e, hxU⟩, (H₂ ⟨a, (hUs (hVp _ ha)).2⟩).2) = i₀ := by
    intro a ha
    rw [← hconst ⟨p (F a), hVp _ ha⟩]
    have key : ∀ (b b' : A) hb hb', b = b' → (H₁ ⟨F b, hb⟩).2 = (H₁ ⟨F b', hb'⟩).2 := by
      rintro b _ _ _ rfl; rfl
    exact (key _ _ _ _ (hgH a (hVp _ ha))).trans (hVi _ ha)
  have h3 : ∀ (v : V) (j : J), (H₁ ⟨F (g (⟨p v, hVp _ v.2⟩, j.1)),
      by rw [mem_preimage, hpg]; exact (hUs (hVp _ v.2)).1⟩).2 = i₀ :=
    fun v j => (hconst ⟨p v, hVp _ v.2⟩ j.1).trans j.2
  have hinv : ∀ (v : V) (j : J), F (g (⟨p v, hVp _ v.2⟩, j.1)) ∈ V := fun v j =>
    hmemV _ _ (by rw [hpg]; exact hVp _ v.2) (h3 v j)
  have := hd₂
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := J) ⟨inferInstance, V, ?_, hV,
    hV.preimage hF, ?_⟩
  · exact hmemV e hxU₁ hxU rfl
  · let H : F ⁻¹' V ≃ₜ V × J :=
    { toFun a := (⟨F a, a.2⟩, ⟨(H₂ ⟨a, (hUs (hVp _ a.2)).2⟩).2, hJ a a.2⟩)
      invFun z := ⟨g (⟨p z.1, hVp _ z.1.2⟩, z.2.1), hinv z.1 z.2⟩
      left_inv a := Subtype.ext (hgH a _)
      right_inv z := by
        refine Prod.ext ?_ (Subtype.ext ?_)
        · have hv := (hUs (hVp _ z.1.2)).1
          have := H₁.injective (a₁ := ⟨F (g (⟨p z.1, hVp _ z.1.2⟩, z.2.1)),
            by rw [mem_preimage, hpg]; exact hv⟩) (a₂ := ⟨z.1, hv⟩)
            (Prod.ext (Subtype.ext (by rw [hH₁, hH₁]; exact hpg _))
              ((h3 z.1 z.2).trans (hVi _ z.1.2).symm))
          have h' := congrArg Subtype.val this
          exact Subtype.ext h'
        · show (H₂ ⟨(H₂.symm _ : (p ∘ F) ⁻¹' U₂), _⟩).2 = z.2.1
          rw [Subtype.coe_eta, Homeomorph.apply_symm_apply]
      continuous_toFun := by
        refine ((hF.comp continuous_subtype_val).subtype_mk _).prodMk
          (Continuous.subtype_mk (continuous_snd.comp (H₂.continuous.comp
            (continuous_subtype_val.subtype_mk _))) _)
      continuous_invFun := by
        refine (hg.comp ?_).subtype_mk _
        exact ((hp.continuous.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk
          _).prodMk (continuous_subtype_val.comp continuous_snd) }
    exact ⟨H, fun a => rfl⟩

theorem t_first_cover {E' : Type*} [TopologicalSpace E'] [PathConnectedSpace E'] (p' : E' → Circle)
    (hp' : IsCoveringMap p') : ∃ F : ℝ → E', IsCoveringMap F ∧ p' ∘ F = expCover := by
  have := t_expCover.locallyPathConnectedSpace
  obtain ⟨e₀⟩ : Nonempty E' := inferInstance
  obtain ⟨s, hs⟩ := Circle.exp_surjective (p' e₀)
  have ht : expCover (s / (2 * π)) = p' e₀ := by
    rw [← hs]; show Circle.exp (2 * π * (s / (2 * π))) = _
    rw [mul_div_cancel₀ s (by positivity)]
  obtain ⟨F, ⟨-, hF⟩, -⟩ := hp'.existsUnique_continuousMap_lifts
    ⟨expCover, expCover_isCoveringMap.continuous⟩ (s / (2 * π)) e₀ ht.symm
  refine ⟨F, isCoveringMap_of_comp hp' ?_ F.continuous, hF⟩
  rw [show p' ∘ F = expCover from hF]
  exact expCover_isCoveringMap

end CoveringGaloisModels

end

namespace CoveringGalois.Sanity

def actionCoverFibreCoord {X : Type*} [TopologicalSpace X] {x₀ : X} {F : Type*}
    [MulAction (FundamentalGroup.Concat X x₀) F] (a : UniversalCover X x₀ × F) :
    Σ y : X, (Path.Homotopic.Quotient y x₀ → F) :=
  ⟨a.1.1, fun δ => (MulOpposite.op (FundamentalGroup.fromPath (a.1.2.trans δ)))⁻¹ • a.2⟩

theorem actionCoverFibreCoord_rel {X : Type*} [TopologicalSpace X] {x₀ : X} {F : Type*}
    [MulAction (FundamentalGroup.Concat X x₀) F] (a b : UniversalCover X x₀ × F)
    (h : ActionCover.Rel X x₀ F a b) : actionCoverFibreCoord a = actionCoverFibreCoord b := by
  obtain ⟨g, rfl⟩ := h
  obtain ⟨⟨y, c⟩, f⟩ := a
  refine Sigma.ext rfl (heq_of_eq (funext fun (δ : Path.Homotopic.Quotient y x₀) => ?_))
  have hk : MulOpposite.op (FundamentalGroup.fromPath
      (((FundamentalGroup.toPath g.unop).trans c).trans δ)) =
        g * MulOpposite.op (FundamentalGroup.fromPath (c.trans δ)) := by
    rw [Path.Homotopic.Quotient.trans_assoc]
    rfl
  show (MulOpposite.op (FundamentalGroup.fromPath (c.trans δ)))⁻¹ • f =
    (MulOpposite.op (FundamentalGroup.fromPath
      (((FundamentalGroup.toPath g.unop).trans c).trans δ)))⁻¹ • g • f
  rw [hk, mul_inv_rev, mul_smul, inv_smul_smul]

theorem actionCover_mk_eq_basepoint {X : Type*} [TopologicalSpace X] {x₀ : X} {F : Type*}
    [MulAction (FundamentalGroup.Concat X x₀) F] (c : Path.Homotopic.Quotient x₀ x₀) (f : F) :
    Quot.mk (ActionCover.Rel X x₀ F) ((⟨x₀, c⟩ : UniversalCover X x₀), f) =
      Quot.mk _ (UniversalCover.basepoint x₀,
        (MulOpposite.op (FundamentalGroup.fromPath c))⁻¹ • f) := by
  refine (Quot.sound ⟨MulOpposite.op (FundamentalGroup.fromPath c), ?_⟩).symm
  show ((⟨x₀, c⟩ : UniversalCover X x₀), f) =
    (⟨x₀, c.trans (Path.Homotopic.Quotient.refl x₀)⟩, _ • _ • f)
  rw [Path.Homotopic.Quotient.trans_refl, smul_inv_smul]

def actionCoverFibreIncl {X : Type*} [TopologicalSpace X] {x₀ : X} {F : Type*}
    [MulAction (FundamentalGroup.Concat X x₀) F] (f : F) :
    {q : ActionCover X x₀ F // ActionCover.proj q = x₀} :=
  ⟨Quot.mk _ (UniversalCover.basepoint x₀, f), rfl⟩

theorem loopTrans_one {X : Type*} [TopologicalSpace X] {x₀ : X} (z : UniversalCover X x₀) :
    UniversalCover.loopTrans 1 z = z := by
  obtain ⟨y, c⟩ := z
  show (⟨y, (Path.Homotopic.Quotient.refl x₀).trans c⟩ : UniversalCover X x₀) = ⟨y, c⟩
  rw [Path.Homotopic.Quotient.refl_trans]

theorem loopTrans_mul {X : Type*} [TopologicalSpace X] {x₀ : X}
    (h g : FundamentalGroup.Concat X x₀) (z : UniversalCover X x₀) :
    UniversalCover.loopTrans (h * g) z =
      UniversalCover.loopTrans h (UniversalCover.loopTrans g z) := by
  obtain ⟨y, c⟩ := z
  show (⟨y, ((FundamentalGroup.toPath h.unop).trans (FundamentalGroup.toPath g.unop)).trans c⟩ :
      UniversalCover X x₀) = ⟨y, (FundamentalGroup.toPath h.unop).trans
        ((FundamentalGroup.toPath g.unop).trans c)⟩
  rw [Path.Homotopic.Quotient.trans_assoc]

theorem loopTrans_basepoint {X : Type} [TopologicalSpace X] {x₀ : X}
    (g : FundamentalGroup.Concat X x₀) :
    UniversalCover.loopTrans g (UniversalCover.basepoint x₀) =
      (⟨x₀, FundamentalGroup.toPath g.unop⟩ : UniversalCover X x₀) := by
  show (⟨x₀, (FundamentalGroup.toPath g.unop).trans (Path.Homotopic.Quotient.refl x₀)⟩ :
      UniversalCover X x₀) = _
  rw [Path.Homotopic.Quotient.trans_refl]

theorem actionCover_rel_equivalence {X : Type*} [TopologicalSpace X] {x₀ : X} {F : Type*}
    [MulAction (FundamentalGroup.Concat X x₀) F] : Equivalence (ActionCover.Rel X x₀ F) := by
  refine ⟨fun a => ⟨1, Prod.ext (loopTrans_one a.1).symm (one_smul _ a.2).symm⟩, ?_, ?_⟩
  · rintro a b ⟨g, rfl⟩
    refine ⟨g⁻¹, Prod.ext ?_ ?_⟩
    · show a.1 = UniversalCover.loopTrans g⁻¹ (UniversalCover.loopTrans g a.1)
      rw [← loopTrans_mul, inv_mul_cancel, loopTrans_one]
    · show a.2 = g⁻¹ • g • a.2
      rw [inv_smul_smul]
  · rintro a b c ⟨g, rfl⟩ ⟨h, rfl⟩
    exact ⟨h * g, Prod.ext (loopTrans_mul h g a.1).symm (mul_smul h g a.2).symm⟩

theorem bijective_actionCoverFibreIncl {X : Type*} [TopologicalSpace X] {x₀ : X} {F : Type*}
    [MulAction (FundamentalGroup.Concat X x₀) F] :
    Function.Bijective (actionCoverFibreIncl (X := X) (x₀ := x₀) (F := F)) := by
  constructor
  · intro f f' h
    have h1 : actionCoverFibreCoord (UniversalCover.basepoint x₀, f) =
        actionCoverFibreCoord (UniversalCover.basepoint x₀, f') :=
      congrArg (Quot.lift actionCoverFibreCoord actionCoverFibreCoord_rel) (congrArg Subtype.val h)
    have h2 := congrFun (eq_of_heq (Sigma.ext_iff.mp h1).2) (Path.Homotopic.Quotient.refl x₀)
    have h3 : MulOpposite.op (FundamentalGroup.fromPath ((Path.Homotopic.Quotient.refl x₀).trans
        (Path.Homotopic.Quotient.refl x₀))) = (1 : FundamentalGroup.Concat X x₀) := by
      rw [Path.Homotopic.Quotient.trans_refl]
      rfl
    have h4 : (MulOpposite.op (FundamentalGroup.fromPath ((Path.Homotopic.Quotient.refl x₀).trans
        (Path.Homotopic.Quotient.refl x₀))))⁻¹ • f =
          (MulOpposite.op (FundamentalGroup.fromPath ((Path.Homotopic.Quotient.refl x₀).trans
            (Path.Homotopic.Quotient.refl x₀))))⁻¹ • f' := h2
    rwa [h3, inv_one, one_smul, one_smul] at h4
  · rintro ⟨q, hq⟩
    induction q using Quot.ind with
    | _ a =>
      obtain ⟨⟨y, c⟩, f⟩ := a
      have hq' : x₀ = y := hq.symm
      subst hq'
      exact ⟨_, Subtype.ext (actionCover_mk_eq_basepoint c f).symm⟩

noncomputable def actionCoverFibreEquiv {X : Type*} [TopologicalSpace X] {x₀ : X} {F : Type*}
    [MulAction (FundamentalGroup.Concat X x₀) F] :
    {q : ActionCover X x₀ F // ActionCover.proj q = x₀} ≃ F :=
  (Equiv.ofBijective _ bijective_actionCoverFibreIncl).symm

theorem actionCoverFibreEquiv_symm_apply {X : Type*} [TopologicalSpace X] {x₀ : X} {F : Type*}
    [MulAction (FundamentalGroup.Concat X x₀) F] (f : F) :
    ((actionCoverFibreEquiv (X := X) (x₀ := x₀)).symm f).1 =
      Quot.mk (ActionCover.Rel X x₀ F) (UniversalCover.basepoint x₀, f) :=
  rfl

theorem actionCoverFibreEquiv_apply_mk {X : Type*} [TopologicalSpace X] {x₀ : X} {F : Type*}
    [MulAction (FundamentalGroup.Concat X x₀) F] (c : Path.Homotopic.Quotient x₀ x₀) (f : F) :
    actionCoverFibreEquiv
        ⟨Quot.mk (ActionCover.Rel X x₀ F) ((⟨x₀, c⟩ : UniversalCover X x₀), f), rfl⟩ =
      (MulOpposite.op (FundamentalGroup.fromPath c))⁻¹ • f := by
  rw [← Equiv.eq_symm_apply]
  exact Subtype.ext ((actionCover_mk_eq_basepoint c f).trans
    (actionCoverFibreEquiv_symm_apply _).symm)

/-- The loop once around the circle is not homotopic to the constant loop: its monodromy on the
fibre of `ℝ → ℝ/ℤ` is the shift by `-1`. -/
theorem circleLoop_ne_refl :
    Path.Homotopic.Quotient.mk circleLoop ≠
      Path.Homotopic.Quotient.refl (0 : AddCircle (1 : ℝ)) := by
  intro h4
  have hne : FundamentalGroup.Concat.mk circleLoop ≠ 1 := by
    intro h1
    have h2 := monodromyAction_circleLoop ⟨0, by simp [circleCover]⟩
    rw [h1, map_one] at h2
    norm_num at h2
  apply hne
  show MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk circleLoop)) =
    MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl _)))
  rw [h4]
  rfl

/-- `U[γ]` keeps the class: over the one-point set `{0}` of the circle, the set `{0}[c₀]` of the
constant class `c₀` holds `[c₀]` only, so the class of the loop once around the circle, which lies
over the same point `0`, is not in it. -/
theorem not_mem_basicSet_singleton_addCircle :
    (⟨0, Path.Homotopic.Quotient.mk circleLoop⟩ : UniversalCover (AddCircle (1 : ℝ)) 0) ∉
      UniversalCover.basicSet {0} (Path.Homotopic.Quotient.refl (0 : AddCircle (1 : ℝ))) := by
  rintro ⟨η, hη, h⟩
  have hη' : η = Path.refl 0 := by
    ext t
    exact hη t
  have h' : Path.Homotopic.Quotient.mk circleLoop =
      (Path.Homotopic.Quotient.refl (0 : AddCircle (1 : ℝ))).trans
        (Path.Homotopic.Quotient.mk η) := h
  rw [hη'] at h'
  exact circleLoop_ne_refl (h'.trans (Path.Homotopic.Quotient.trans_refl _))

/-- Over a path-connected space the projection `p([γ]) = γ(1)` is onto. -/
theorem surjective_proj {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] (x₀ : X) :
    Function.Surjective (UniversalCover.proj (X := X) (x₀ := x₀)) := fun y =>
  ⟨⟨y, Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ y)⟩, rfl⟩

/-- For the line, the projection is continuous for the topology generated by the sets `U[γ]`:
around `γ(1)` a ball `U` inside a given open set is in `𝒰`, and `p` maps `U[γ]` into `U`. -/
theorem continuous_proj_real : Continuous (UniversalCover.proj (X := ℝ) (x₀ := 0)) := by
  refine continuous_def.mpr fun V hV => isOpen_iff_forall_mem_open.mpr fun z hz => ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV z.1 hz
  have hU : UniversalCover.IsBasicOpen ℝ (Metric.ball z.1 ε) :=
    ⟨Metric.isOpen_ball, (convex_ball _ _).isPathConnected (Metric.nonempty_ball.mpr hε),
      fun _ _ => MonoidHom.ext fun _ => MulOpposite.unop_injective (Subsingleton.elim _ _)⟩
  have hz' := mem_basicSet_and_isOpen hU (Metric.mem_ball_self hε) z.2
  refine ⟨UniversalCover.basicSet (Metric.ball z.1 ε) z.2, ?_, hz'.2, hz'.1⟩
  rintro w ⟨η, hη, -⟩
  have h1 := hη 1
  rw [η.target] at h1
  exact hball h1

end CoveringGalois.Sanity

end

noncomputable section

namespace CoveringGalois.Sanity

/-- Under the standing assumptions of the construction (`X` path-connected, locally
path-connected and semilocally simply connected), the end point map `p([γ]) = γ(1)` is a covering
map for the topology generated by the sets `U[γ]`. -/
theorem isCoveringMap_proj {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] (x₀ : X) :
    IsCoveringMap (UniversalCover.proj : UniversalCover X x₀ → X) :=
  UniversalCover.isCoveringMap_proj SemilocallySimplyConnectedSpace.semilocallySimplyConnected

/-- Under the standing assumptions the end point map is continuous and a local homeomorphism. -/
theorem continuous_proj_and_isLocalHomeomorph {X : Type*} [TopologicalSpace X]
    [PathConnectedSpace X] [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X]
    (x₀ : X) :
    Continuous (UniversalCover.proj : UniversalCover X x₀ → X) ∧
      IsLocalHomeomorph (UniversalCover.proj : UniversalCover X x₀ → X) :=
  ⟨(isCoveringMap_proj x₀).continuous, (isCoveringMap_proj x₀).isLocalHomeomorph⟩

/-- Under the standing assumptions the space of classes of paths is simply connected; in
particular it is path-connected. -/
theorem simplyConnectedSpace_universalCover {X : Type*} [TopologicalSpace X]
    [PathConnectedSpace X] [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X]
    (x₀ : X) :
    SimplyConnectedSpace (UniversalCover X x₀) ∧ PathConnectedSpace (UniversalCover X x₀) := by
  have h : SimplyConnectedSpace (UniversalCover X x₀) :=
    UniversalCover.simplyConnectedSpace SemilocallySimplyConnectedSpace.semilocallySimplyConnected
  exact ⟨h, inferInstance⟩

/-- Under the standing assumptions `(X̃, p)` is a universal covering of `X` in the sense of
`IsUniversalCoveringMap`. -/
theorem isUniversalCoveringMap_proj {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] (x₀ : X) :
    IsUniversalCoveringMap (UniversalCover.proj : UniversalCover X x₀ → X) :=
  ⟨inferInstance, inferInstance, isCoveringMap_proj x₀, (simplyConnectedSpace_universalCover x₀).1⟩

/-- The sets `U[γ]` are sheets: for `U ∈ 𝒰` and a path `γ` from `x₀` ending in `U`, the end point
map carries `U[γ]` bijectively onto `U`.  It is onto `U` because `U` is path-connected, and
injective because two paths in `U` with the same end points are homotopic in `X`. -/
theorem bijOn_proj_basicSet {X : Type*} [TopologicalSpace X] {x₀ y : X} {U : Set X}
    (hU : UniversalCover.IsBasicOpen X U) (hy : y ∈ U) (c : Path.Homotopic.Quotient x₀ y) :
    BijOn (UniversalCover.proj : UniversalCover X x₀ → X) (UniversalCover.basicSet U c) U := by
  refine ⟨?_, ?_, ?_⟩
  · rintro z ⟨η, hη, -⟩
    have h1 := hη 1
    rwa [η.target] at h1
  · rintro ⟨u, d⟩ ⟨η, hη, hd⟩ ⟨u', d'⟩ ⟨η', hη', hd'⟩ (huu : u = u')
    subst huu
    have hd1 : d = c.trans (Path.Homotopic.Quotient.mk η) := hd
    have hd2 : d' = c.trans (Path.Homotopic.Quotient.mk η') := hd'
    have hmem : ∀ t, (η.trans η'.symm) t ∈ U := fun t => by
      rw [Path.trans_apply]
      split_ifs
      · exact hη _
      · exact hη' _
    let l : Path (⟨y, hy⟩ : U) ⟨y, hy⟩ :=
      { toFun := fun t => ⟨(η.trans η'.symm) t, hmem t⟩
        continuous_toFun := (η.trans η'.symm).continuous.subtype_mk hmem
        source' := Subtype.ext (η.trans η'.symm).source
        target' := Subtype.ext (η.trans η'.symm).target }
    have h2 := congrArg MulOpposite.unop
      (DFunLike.congr_fun (hU.2.2 y hy) (FundamentalGroup.Concat.mk l))
    change FundamentalGroup.mapOfEq _ _
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) = 1 at h2
    rw [FundamentalGroup.mapOfEq_apply] at h2
    have h3 : (Path.Homotopic.Quotient.mk η).trans (Path.Homotopic.Quotient.mk η').symm =
        Path.Homotopic.Quotient.refl y := h2
    have h4 : Path.Homotopic.Quotient.mk η = Path.Homotopic.Quotient.mk η' := by
      have h5 := congrArg (fun q => q.trans (Path.Homotopic.Quotient.mk η')) h3
      simpa [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans] using h5
    rw [hd1, hd2, h4]
  · intro u hu
    obtain ⟨η, hη⟩ := hU.2.1.joinedIn y hy u hu
    exact ⟨⟨u, c.trans (Path.Homotopic.Quotient.mk η)⟩, ⟨η, hη, rfl⟩, rfl⟩

/-- Lifting of paths in `X̃`: for a covering map structure on `p`, the lift of a path `γ` that
starts at the class `c` ends at the class of `c·γ`.  In particular the lift of a path `γ` from
`x₀` that starts at the constant class ends at `[γ]`. -/
theorem monodromy_proj {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] (x₀ : X)
    (cov : IsCoveringMap (UniversalCover.proj : UniversalCover X x₀ → X)) {x y : X}
    (c : Path.Homotopic.Quotient x₀ x) (γ : Path.Homotopic.Quotient x y) :
    (cov.monodromy γ ⟨⟨x, c⟩, rfl⟩ : UniversalCover X x₀) = ⟨y, c.trans γ⟩ :=
  UniversalCover.monodromy_proj SemilocallySimplyConnectedSpace.semilocallySimplyConnected c γ

/-- The base point is the one point of `X̃` from which lifting recovers the classes: the lift of a
path `γ` from `x₀` that starts at the base point ends at `[γ]`. -/
theorem monodromy_proj_basepoint {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] (x₀ : X)
    (cov : IsCoveringMap (UniversalCover.proj : UniversalCover X x₀ → X)) {y : X}
    (γ : Path.Homotopic.Quotient x₀ y) :
    (cov.monodromy γ ⟨UniversalCover.basepoint x₀, rfl⟩ : UniversalCover X x₀) = ⟨y, γ⟩ := by
  refine (monodromy_proj x₀ cov (Path.Homotopic.Quotient.refl x₀) γ).trans ?_
  rw [Path.Homotopic.Quotient.refl_trans]

/-- The loops at `x₀` act on `X̃` through `UniversalCover.loopTrans` by covering transformations,
and `p` is the quotient by this action: the end point map is a quotient covering map for it. -/
theorem isQuotientCoveringMap_proj {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] (x₀ : X) :
    letI : MulAction (FundamentalGroup.Concat X x₀) (UniversalCover X x₀) :=
      { smul := UniversalCover.loopTrans, one_smul := loopTrans_one, mul_smul := loopTrans_mul }
    IsQuotientCoveringMap (UniversalCover.proj : UniversalCover X x₀ → X)
      (FundamentalGroup.Concat X x₀) :=
  UniversalCover.isQuotientCoveringMap_proj
    SemilocallySimplyConnectedSpace.semilocallySimplyConnected

/-- The universal cover of the circle is the real line over `t ↦ exp (2πit)`: there is a
homeomorphism `φ` from the space of classes of paths starting at `1` onto `ℝ`, over the circle,
which sends the constant class to `0` and the class of the loop once around to `1`. -/
theorem universalCover_circle_homeomorph_real :
    ∃ φ : UniversalCover Circle 1 ≃ₜ ℝ,
      (∀ z, CoveringGaloisModels.expCover (φ z) = z.proj) ∧
        φ (UniversalCover.basepoint 1) = 0 ∧
          φ ⟨1, Path.Homotopic.Quotient.mk CoveringGaloisModels.circleLoop⟩ = 1 := by
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  have : LocallyPathConnectedSpace Circle :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
  have hX := ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 1)) Circle
  have cov := CoveringGaloisModels.expCover_isCoveringMap
  obtain ⟨φ, hφ⟩ := UniversalCover.exists_homeomorph_of_simplyConnectedSpace hX cov
    (e₀ := (0 : ℝ)) CoveringGaloisModels.expCover_zero
  refine ⟨φ, fun z => ?_, ?_, ?_⟩
  · rw [hφ]
    exact (cov.monodromy z.2 _).2
  · rw [hφ]
    change (cov.monodromy (Path.Homotopic.Quotient.refl 1) ⟨0, _⟩ : ℝ) = 0
    rw [cov.monodromy_refl]
    rfl
  · refine (hφ _).trans ?_
    have h1 : cov.monodromyAction 1 (FundamentalGroup.Concat.mk CoveringGaloisModels.circleLoop)
        ⟨1, CoveringGaloisModels.expCover_one⟩ = ⟨0, CoveringGaloisModels.expCover_zero⟩ :=
      Subtype.ext CoveringGaloisModels.t_sep_monodromy
    change (cov.monodromyPerm 1 _)⁻¹ _ = _ at h1
    rw [Equiv.Perm.inv_eq_iff_eq] at h1
    exact (congrArg Subtype.val h1).symm

/-- The covering space attached to an action: under the standing assumptions the map
`X̃_ρ → X` that sends the class of `([γ], x)` to `γ(1)` is a covering map. -/
theorem isCoveringMap_actionCover_proj {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] (x₀ : X) (F : Type*)
    [MulAction (FundamentalGroup.Concat X x₀) F] :
    IsCoveringMap (ActionCover.proj : ActionCover X x₀ F → X) :=
  ActionCover.isCoveringMap_proj SemilocallySimplyConnectedSpace.semilocallySimplyConnected

/-- The covering space attached to `ρ` has monodromy `ρ`: on the fibre over `x₀`, identified
with `F` through `x ↦ ([x₀], x)`, a loop `λ` acts as `ρ([λ])`. -/
theorem monodromyAction_actionCover {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] {x₀ : X} {F : Type*}
    [MulAction (FundamentalGroup.Concat X x₀) F]
    (cov : IsCoveringMap (ActionCover.proj : ActionCover X x₀ F → X))
    (g : FundamentalGroup.Concat X x₀) (f : F) :
    (cov.monodromyAction x₀ g
        ⟨Quot.mk (ActionCover.Rel X x₀ F) (UniversalCover.basepoint x₀, f), rfl⟩ :
        ActionCover X x₀ F) =
      Quot.mk (ActionCover.Rel X x₀ F) (UniversalCover.basepoint x₀, g • f) :=
  ActionCover.monodromyAction_mk_basepoint
    SemilocallySimplyConnectedSpace.semilocallySimplyConnected cov g f

/-- The bijection of the fibre of `X̃_ρ` over `x₀` with `F` carries the action of the loops on
the fibre to the action `ρ`. -/
theorem actionCoverFibreEquiv_monodromyAction {X : Type*} [TopologicalSpace X]
    [PathConnectedSpace X] [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X]
    {x₀ : X} {F : Type*} [MulAction (FundamentalGroup.Concat X x₀) F]
    (cov : IsCoveringMap (ActionCover.proj : ActionCover X x₀ F → X))
    (g : FundamentalGroup.Concat X x₀) (f : F) :
    actionCoverFibreEquiv (cov.monodromyAction x₀ g (actionCoverFibreEquiv.symm f)) = g • f :=
  (actionCoverFibreEquiv.eq_symm_apply.mp
    (Subtype.ext (monodromyAction_actionCover cov g f)))

/-- The first listed example: for a covering space `p : E → X` and the action `ρ` of the loops
at `x₀` on the fibre `p⁻¹(x₀)`, the covering space `X̃_ρ` is isomorphic to `E` over `X`, the class
of `([γ], e)` going to the end point of the lift of `γ` that starts at `e`. -/
theorem exists_homeomorph_actionCover_fibre {X : Type*} [TopologicalSpace X]
    [PathConnectedSpace X] [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X]
    {E : Type*} [TopologicalSpace E] {p : E → X} (cov : IsCoveringMap p) (x₀ : X) :
    letI : MulAction (FundamentalGroup.Concat X x₀) (p ⁻¹' {x₀}) :=
      MulAction.compHom _ (cov.monodromyAction x₀)
    ∃ h : ActionCover X x₀ (p ⁻¹' {x₀}) ≃ₜ E, (∀ a, p (h a) = ActionCover.proj a) ∧
      ∀ (y : X) (c : Path.Homotopic.Quotient x₀ y) (e : p ⁻¹' {x₀}),
        h (Quot.mk (ActionCover.Rel X x₀ (p ⁻¹' {x₀})) ((⟨y, c⟩ : UniversalCover X x₀), e)) =
          cov.monodromy c e :=
  cov.exists_homeomorph_actionCover SemilocallySimplyConnectedSpace.semilocallySimplyConnected x₀

/-- A nontrivial covering space attached to an action: for the action of the loops of the circle
on the two points `1`, `-1` of the fibre of `z ↦ z²`, which the loop once around exchanges, the
covering space `X̃_ρ` is the double cover `z ↦ z²` of the circle. -/
theorem exists_homeomorph_actionCover_sqCover :
    letI : MulAction (FundamentalGroup.Concat Circle 1) (CoveringGaloisModels.sqCover ⁻¹' {1}) :=
      MulAction.compHom _ (CoveringGaloisModels.t_sep_sqCover_isCoveringMap.monodromyAction 1)
    ∃ h : ActionCover Circle 1 (CoveringGaloisModels.sqCover ⁻¹' {1}) ≃ₜ Circle,
      ∀ a, h a ^ 2 = ActionCover.proj a := by
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  have : LocallyPathConnectedSpace Circle :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
  have := Circle.semilocallySimplyConnectedSpace
  obtain ⟨h, hh, -⟩ :=
    exists_homeomorph_actionCover_fibre CoveringGaloisModels.t_sep_sqCover_isCoveringMap 1
  exact ⟨h, hh⟩

/-- Under the standing assumptions every fibre of `X̃_ρ → X` has as many points as `F`. -/
theorem card_fibre_actionCover {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] {x₀ : X} {F : Type*}
    [MulAction (FundamentalGroup.Concat X x₀) F] (x : X) :
    Nat.card ((ActionCover.proj : ActionCover X x₀ F → X) ⁻¹' {x}) = Nat.card F := by
  have cov := isCoveringMap_actionCover_proj x₀ F
  obtain ⟨γ⟩ : Nonempty (Path.Homotopic.Quotient x₀ x) :=
    ⟨Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ x)⟩
  exact Nat.card_congr ((Equiv.ofBijective _ (cov.monodromy_bijective γ)).symm.trans
    actionCoverFibreEquiv)

/-- The second listed example: for a homomorphism `ρ` from the loops at `x₀` to the permutations
of `n` symbols, `X̃_ρ → X` is a covering space with `n` sheets. -/
theorem actionCover_perm_fin {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X] (x₀ : X) (n : ℕ)
    (ρ : FundamentalGroup.Concat X x₀ →* Equiv.Perm (Fin n)) :
    letI : MulAction (FundamentalGroup.Concat X x₀) (Fin n) := MulAction.compHom (Fin n) ρ
    IsCoveringMap (ActionCover.proj : ActionCover X x₀ (Fin n) → X) ∧
      ∀ x : X, Nat.card ((ActionCover.proj : ActionCover X x₀ (Fin n) → X) ⁻¹' {x}) = n := by
  let _ : MulAction (FundamentalGroup.Concat X x₀) (Fin n) := MulAction.compHom (Fin n) ρ
  exact ⟨isCoveringMap_actionCover_proj x₀ (Fin n),
    fun x => (card_fibre_actionCover x).trans (Nat.card_fin n)⟩

/-- A member of `𝒰` that is not simply connected: the punctured plane in `ℂ`. It is open and
path-connected, and its loops are null-homotopic in `ℂ`, which is all that `𝒰` asks. -/
theorem isBasicOpen_compl_zero_complex : UniversalCover.IsBasicOpen ℂ {0}ᶜ :=
  ⟨isOpen_compl_singleton, Complex.isPathConnected_compl_zero, fun _ _ =>
    MonoidHom.ext fun _ => MulOpposite.unop_injective (Subsingleton.elim _ _)⟩

/-- … while the punctured plane itself is not simply connected: asking that the members of `𝒰` be
simply connected is a different condition. -/
theorem not_simplyConnectedSpace_compl_zero_complex :
    ¬ SimplyConnectedSpace (({0}ᶜ : Set ℂ)) :=
  Complex.not_simplyConnectedSpace_compl_zero

/-- The image of `p` is the path component of the base point, for every space: a class of paths
from `x₀` ends in the path component of `x₀`, and every point of it is such an end. -/
theorem range_proj {X : Type*} [TopologicalSpace X] (x₀ : X) :
    range (UniversalCover.proj (X := X) (x₀ := x₀)) = pathComponent x₀ := by
  ext y
  constructor
  · rintro ⟨⟨y', c⟩, rfl⟩
    obtain ⟨γ⟩ := c
    exact ⟨γ⟩
  · rintro ⟨γ⟩
    exact ⟨⟨y, Path.Homotopic.Quotient.mk γ⟩, rfl⟩

/-- On the two-point discrete space the classes of paths from `false` all end at `false`: `p`
misses `true`. -/
theorem not_surjective_proj_bool :
    ¬ Function.Surjective (UniversalCover.proj (X := Bool) (x₀ := false)) := by
  intro h
  have hmem : true ∈ range (UniversalCover.proj (X := Bool) (x₀ := false)) := h true
  rw [range_proj] at hmem
  obtain ⟨γ⟩ := hmem
  exact Bool.false_ne_true
    ((isPreconnected_range γ.continuous).subsingleton ⟨0, γ.source⟩ ⟨1, γ.target⟩)

end CoveringGalois.Sanity

end
