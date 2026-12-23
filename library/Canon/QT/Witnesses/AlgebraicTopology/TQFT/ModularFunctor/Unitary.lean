import Canon.AlgebraicTopology.TQFT.ModularFunctor.Unitary
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Instances.AddCircle.Defs


open CategoryTheory Manifold Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.TQFT.ModularFunctor.Unitary

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)

def emptyOrientation {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [IsEmpty M] (m : ℕ) : TangentOrientation I M m where
  toFun x := isEmptyElim x
  exists_frame x := isEmptyElim x

def emptySurface3 : ClosedOrientedManifold.{0} 2 :=
  letI : TopologicalSpace PEmpty.{1} := ⊥
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 2)) PEmpty.{1} := ChartedSpace.empty _ _
  { carrier := PEmpty
    isManifold := IsManifold.empty _
    orientation := emptyOrientation _ _ _ }

instance : IsEmpty emptySurface3.carrier := inferInstanceAs (IsEmpty PEmpty)

variable (C : Type*) [Category C] [Limits.HasZeroMorphisms C]

def emptyColored : ColoredSurface C :=
  letI : TopologicalSpace PEmpty.{1} := ⊥
  letI : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)) PEmpty.{1} :=
    ChartedSpace.empty _ _
  { carrier := PEmpty
    isManifold := IsManifold.empty _
    orientation := emptyOrientation _ _ _
    circle := PEmpty
    basepoint := fun c => isEmptyElim c
    basepoint_mem := fun c => isEmptyElim c
    existsUnique_basepoint := fun y _ => isEmptyElim y
    sign := fun c => isEmptyElim c
    color := fun c => isEmptyElim c }

instance : IsEmpty (emptyColored C).carrier := inferInstanceAs (IsEmpty PEmpty)

instance : IsEmpty (emptyColored C).circle := inferInstanceAs (IsEmpty PEmpty)

def emptyHomeo : emptySurface3.carrier ≃ₜ (emptyColored C).carrier where
  toFun x := isEmptyElim x
  invFun y := isEmptyElim y
  left_inv x := isEmptyElim x
  right_inv y := isEmptyElim y
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

theorem isModelOf_empty : (emptyColored C).IsModelOf emptySurface3 (emptyHomeo C) :=
  ⟨inferInstance, fun x => isEmptyElim x, fun x => isEmptyElim x⟩

def lineHilb : FdHilb := FdHilb.mk ℂ

theorem finrank_lineHilb : Module.finrank ℂ lineHilb = 1 := Module.finrank_self ℂ


def qubit : FdHilb := FdHilb.mk (EuclideanSpace ℂ (ZMod 2))

theorem finrank_qubit : Module.finrank ℂ qubit = 2 := by
  show Module.finrank ℂ (EuclideanSpace ℂ (ZMod 2)) = 2
  rw [finrank_euclideanSpace, ZMod.card]

def projQubit : ProjFdHilb := ProjFdHilb.of qubit

def sgnCircle (n : ZMod 2) : Circle := if n = 0 then 1 else -1

def sgn (n : ZMod 2) : ℂ := if n = 0 then 1 else -1

theorem coe_sgnCircle (n : ZMod 2) : (sgnCircle n : ℂ) = sgn n := by
  unfold sgnCircle sgn; split_ifs <;> simp

theorem one_add_one_zmod2 : (1 : ZMod 2) + 1 = 0 := by decide

theorem zmod2_cases (n : ZMod 2) : n = 0 ∨ n = 1 := by revert n; decide

theorem sgn_add (m n : ZMod 2) : sgn (m + n) = sgn m * sgn n := by
  rcases zmod2_cases m with rfl | rfl <;> rcases zmod2_cases n with rfl | rfl <;>
    simp [sgn, one_add_one_zmod2]

theorem sgn_mul_self (n : ZMod 2) : sgn n * sgn n = 1 := by
  rcases zmod2_cases n with rfl | rfl <;> simp [sgn]

def pauli (a b : ZMod 2) : qubit ⟶ qubit :=
  show EuclideanSpace ℂ (ZMod 2) →ₗ[ℂ] EuclideanSpace ℂ (ZMod 2) from
  { toFun v := WithLp.toLp 2 fun i => sgn (b * i) * v (i + a)
    map_add' v w := by ext i; simp [mul_add]
    map_smul' c v := by ext i; simp; ring }

theorem pauli_apply (a b : ZMod 2) (v : EuclideanSpace ℂ (ZMod 2)) (i : ZMod 2) :
    (show EuclideanSpace ℂ (ZMod 2) →ₗ[ℂ] EuclideanSpace ℂ (ZMod 2) from pauli a b) v i =
      sgn (b * i) * v (i + a) := rfl

theorem pauli_zero : pauli 0 0 = 𝟙 qubit := by
  apply LinearMap.ext; intro (v : EuclideanSpace ℂ (ZMod 2)); refine PiLp.ext fun i => ?_
  show sgn (0 * i) * v (i + 0) = v i
  simp [sgn]

theorem pauli_add (a b c d : ZMod 2) :
    pauli (a + c) (b + d) = sgn (d * a) • (pauli c d ≫ pauli a b) := by
  apply LinearMap.ext; intro (v : EuclideanSpace ℂ (ZMod 2)); refine PiLp.ext fun i => ?_
  show sgn ((b + d) * i) * v (i + (a + c)) =
    sgn (d * a) * (sgn (b * i) * (sgn (d * (i + a)) * v (i + a + c)))
  have key : sgn (b * i) * sgn (d * (i + a)) = sgn (d * a) * sgn ((b + d) * i) := by
    rw [← sgn_add, ← sgn_add]; congr 1; ring
  rw [add_assoc]
  linear_combination (-(sgn (d * a) * v (i + (a + c)))) * key -
    (sgn ((b + d) * i) * v (i + (a + c))) * sgn_mul_self (d * a)

abbrev Klein : Type := CategoryTheory.SingleObj (Multiplicative (ZMod 2 × ZMod 2))

def pauliRep : ProjectiveFunctor Klein FdHilb where
  obj _ := qubit
  map g := pauli (Multiplicative.toAdd g).1 (Multiplicative.toAdd g).2
  map_id _ := pauli_zero
  exists_map_comp f g := by
    refine ⟨sgnCircle ((Multiplicative.toAdd f).2 * (Multiplicative.toAdd g).1), ?_⟩
    rw [coe_sgnCircle, CategoryTheory.SingleObj.comp_as_mul, toAdd_mul]
    exact pauli_add _ _ _ _

theorem pauli_anticomm : pauli 1 0 ≫ pauli 0 1 = -(pauli 0 1 ≫ pauli 1 0) := by
  apply LinearMap.ext; intro (v : EuclideanSpace ℂ (ZMod 2)); refine PiLp.ext fun i => ?_
  show sgn (1 * i) * (sgn (0 * (i + 0)) * v (i + 0 + 1)) =
    -(sgn (0 * i) * (sgn (1 * (i + 1)) * v (i + 1 + 0)))
  rcases zmod2_cases i with rfl | rfl <;> simp [sgn, one_add_one_zmod2]


instance : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

abbrev S1 : Type := AddCircle (1 : ℝ)

abbrev Torus : Type := S1 × S1

abbrev HH : Type := ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)

def lift (a : ℝ) (x : S1) : ℝ := (AddCircle.equivIco 1 a x : ℝ)

theorem lift_mem (a : ℝ) (x : S1) : lift a x ∈ Ico a (a + 1) := (AddCircle.equivIco 1 a x).2

theorem coe_lift (a : ℝ) (x : S1) : ((lift a x : ℝ) : S1) = x :=
  (AddCircle.equivIco 1 a).symm_apply_apply x

theorem lift_coe {a t : ℝ} (h : t ∈ Ico a (a + 1)) : lift a (t : S1) = t :=
  AddCircle.equivIco_coe_of_mem h

theorem lift_coe_eq (a t : ℝ) : lift a (t : S1) = t - ⌊t - a⌋ := by
  have hm : t - ⌊t - a⌋ ∈ Ico a (a + 1) :=
    ⟨by linarith [Int.floor_le (t - a)], by linarith [Int.lt_floor_add_one (t - a)]⟩
  have hc : ((t - ⌊t - a⌋ : ℝ) : S1) = t := by
    rw [AddCircle.coe_sub, sub_eq_self, AddCircle.coe_eq_zero_iff]
    exact ⟨⌊t - a⌋, by simp⟩
  rw [← hc, lift_coe hm]

theorem lift_ne {a : ℝ} {x : S1} (hx : x ≠ (a : S1)) : lift a x ∈ Ioo a (a + 1) := by
  refine ⟨lt_of_le_of_ne (lift_mem a x).1 fun h => hx ?_, (lift_mem a x).2⟩
  rw [← coe_lift a x, ← h]

theorem coe_ne_of_mem {a t : ℝ} (h : t ∈ Ioo a (a + 1)) : (t : S1) ≠ (a : S1) := by
  intro he
  have h1 := lift_coe (Ioo_subset_Ico_self h)
  rw [he, lift_coe (left_mem_Ico.2 (by linarith))] at h1
  exact h.1.ne h1

theorem lift_eventually (a t₀ : ℝ) (h : (t₀ : S1) ≠ (a : S1)) :
    ∀ᶠ t : ℝ in 𝓝 t₀, lift a (t : S1) = t - ⌊t₀ - a⌋ := by
  have hne : (⌊t₀ - a⌋ : ℝ) ≠ t₀ - a := fun he => h (by
    rw [show t₀ = a + ⌊t₀ - a⌋ by linarith, AddCircle.coe_add, add_eq_left,
      AddCircle.coe_eq_zero_iff]
    exact ⟨⌊t₀ - a⌋, by simp⟩)
  have hlt : (⌊t₀ - a⌋ : ℝ) < t₀ - a := lt_of_le_of_ne (Int.floor_le _) hne
  have hU : Ioo ((⌊t₀ - a⌋ : ℝ) + a) (⌊t₀ - a⌋ + 1 + a) ∈ 𝓝 t₀ :=
    isOpen_Ioo.mem_nhds ⟨by linarith, by linarith [Int.lt_floor_add_one (t₀ - a)]⟩
  filter_upwards [hU] with t ht
  rw [lift_coe_eq, Int.floor_eq_iff.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩]

theorem half_ne_zero : ((1 / 2 : ℝ) : S1) ≠ 0 := by
  intro h
  have h1 := lift_coe (a := 0) (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [h, ← AddCircle.coe_zero (p := (1 : ℝ)) , lift_coe ⟨le_rfl, by norm_num⟩] at h1
  norm_num at h1

theorem ne_coe_lift_add_half (x : S1) : x ≠ ((lift 0 x + 1 / 2 : ℝ) : S1) := by
  intro h
  rw [AddCircle.coe_add, coe_lift] at h
  exact half_ne_zero (left_eq_add.1 h)

def vec1 (t : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ => t

@[simp] theorem vec1_apply (t : ℝ) (i : Fin 1) : vec1 t i = t := rfl

theorem vec1_eq (v : EuclideanSpace ℝ (Fin 1)) : vec1 (v 0) = v := by
  refine PiLp.ext fun i => ?_
  rw [Subsingleton.elim i 0]; rfl

def chart (a b : ℝ) : OpenPartialHomeomorph Torus HH where
  toFun p := (vec1 (lift a p.1), ⟨vec1 (lift b p.2 - b + 1), by
    show 0 ≤ lift b p.2 - b + 1; linarith [(lift_mem b p.2).1]⟩)
  invFun q := (((q.1 0 : ℝ) : S1), ((q.2.1 0 + b - 1 : ℝ) : S1))
  source := {(a : S1)}ᶜ ×ˢ {(b : S1)}ᶜ
  target := {q | q.1 0 ∈ Ioo a (a + 1) ∧ q.2.1 0 ∈ Ioo 1 2}
  map_source' p hp := by
    have h1 := lift_ne hp.1
    have h2 := lift_ne hp.2
    exact ⟨h1, by show lift b p.2 - b + 1 ∈ Ioo 1 2; constructor <;> linarith [h2.1, h2.2]⟩
  map_target' q hq := by
    refine ⟨coe_ne_of_mem hq.1, coe_ne_of_mem ?_⟩
    constructor <;> linarith [hq.2.1, hq.2.2]
  left_inv' p _ := by
    refine Prod.ext (coe_lift a p.1) ?_
    show ((lift b p.2 - b + 1 + b - 1 : ℝ) : S1) = p.2
    rw [show lift b p.2 - b + 1 + b - 1 = lift b p.2 by ring, coe_lift]
  right_inv' q hq := by
    have h1 : lift a ((q.1 0 : ℝ) : S1) = q.1 0 := lift_coe (Ioo_subset_Ico_self hq.1)
    have h2 : lift b ((q.2.1 0 + b - 1 : ℝ) : S1) = q.2.1 0 + b - 1 :=
      lift_coe ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
    refine Prod.ext ?_ (Subtype.ext ?_)
    · show vec1 (lift a _) = q.1
      rw [h1, vec1_eq]
    · show vec1 (lift b _ - b + 1) = q.2.1
      rw [h2, show q.2.1 0 + b - 1 - b + 1 = q.2.1 0 by ring, vec1_eq]
  open_source := isOpen_compl_singleton.prod isOpen_compl_singleton
  open_target := by
    have c1 : Continuous fun q : HH => q.1 0 :=
      (PiLp.continuous_apply 2 _ 0).comp continuous_fst
    have c2 : Continuous fun q : HH => q.2.1 0 :=
      (PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_snd)
    exact (isOpen_Ioo.preimage c1).inter (isOpen_Ioo.preimage c2)
  continuousOn_toFun := by
    refine continuousOn_of_forall_continuousAt fun p hp => ?_
    have l1 : ContinuousAt (fun x : S1 => lift a x) p.1 :=
      continuousAt_subtype_val.comp (AddCircle.continuousAt_equivIco 1 a hp.1)
    have l2 : ContinuousAt (fun x : S1 => lift b x) p.2 :=
      continuousAt_subtype_val.comp (AddCircle.continuousAt_equivIco 1 b hp.2)
    have v1 : Continuous vec1 := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ =>
      continuous_id)
    refine ContinuousAt.prodMk (v1.continuousAt.comp (l1.comp continuousAt_fst)) ?_
    refine Topology.IsInducing.subtypeVal.continuousAt_iff.2 (v1.continuousAt.comp ?_)
    exact (((l2.comp continuousAt_snd).sub continuousAt_const).add continuousAt_const)
  continuousOn_invFun := by
    have c1 : Continuous fun q : HH => q.1 0 :=
      (PiLp.continuous_apply 2 _ 0).comp continuous_fst
    have c2 : Continuous fun q : HH => q.2.1 0 :=
      (PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_snd)
    exact ((AddCircle.continuous_mk' 1).comp c1).prodMk
      ((AddCircle.continuous_mk' 1).comp ((c2.add continuous_const).sub continuous_const))
      |>.continuousOn

instance : ChartedSpace HH Torus where
  atlas := {e | ∃ a b, e = chart a b}
  chartAt p := chart (lift 0 p.1 + 1 / 2) (lift 0 p.2 + 1 / 2)
  mem_chart_source p := ⟨ne_coe_lift_add_half p.1, ne_coe_lift_add_half p.2⟩
  chart_mem_atlas _ := ⟨_, _, rfl⟩

theorem range_mem_nhds (w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
    (hw : 0 < w.2 0) : range (𝓑 1) ∈ 𝓝 w := by
  rw [ModelWithCorners.range_prod, range_modelWithCornersEuclideanHalfSpace]
  refine prod_mem_nhds (by simp) (Filter.mem_of_superset ?_ fun y h =>
    le_of_lt (show (0 : ℝ) < y 0 from h))
  exact (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).mem_nhds hw

theorem chart_trans_eventually (a b a' b' : ℝ) (q : HH) (hq : q ∈ (chart a b).target)
    (hq' : (chart a b).symm q ∈ (chart a' b').source) :
    ∃ c : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
      (𝓑 1 ∘ ((chart a b).symm ≫ₕ chart a' b') ∘ (𝓑 1).symm) =ᶠ[𝓝 ((𝓑 1) q)]
        fun z => z + c := by
  have h1 : ((q.1 0 : ℝ) : S1) ≠ (a' : S1) := hq'.1
  have h2 : ((q.2.1 0 + b - 1 : ℝ) : S1) ≠ (b' : S1) := hq'.2
  have c1 : Continuous fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) => z.1 0 :=
    (PiLp.continuous_apply 2 _ 0).comp continuous_fst
  have c2 : Continuous fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) => z.2 0 :=
    (PiLp.continuous_apply 2 _ 0).comp continuous_snd
  have E1 : ∀ᶠ z in 𝓝 ((𝓑 1) q), lift a' ((z.1 0 : ℝ) : S1) = z.1 0 - ⌊q.1 0 - a'⌋ :=
    (c1.tendsto ((𝓑 1) q)).eventually (lift_eventually a' (q.1 0) h1)
  have E2 : ∀ᶠ z in 𝓝 ((𝓑 1) q), lift b' ((z.2 0 + b - 1 : ℝ) : S1) =
      z.2 0 + b - 1 - ⌊q.2.1 0 + b - 1 - b'⌋ :=
    (((c2.add continuous_const).sub continuous_const).tendsto ((𝓑 1) q)).eventually
      (lift_eventually b' (q.2.1 0 + b - 1) h2)
  have E3 : ∀ᶠ z in 𝓝 ((𝓑 1) q), (0 : ℝ) < z.2 0 :=
    (c2.tendsto ((𝓑 1) q)).eventually ((isOpen_lt continuous_const continuous_id).mem_nhds
      (show (0 : ℝ) < q.2.1 0 from lt_trans zero_lt_one hq.2.1))
  refine ⟨(vec1 (-⌊q.1 0 - a'⌋), vec1 (b - 1 - ⌊q.2.1 0 + b - 1 - b'⌋ - b' + 1)), ?_⟩
  filter_upwards [E1, E2, E3] with z hz1 hz2 hz3
  have e2 : ((𝓡∂ 1).symm z.2).1 = z.2 :=
    (𝓡∂ 1).right_inv (by rw [range_modelWithCornersEuclideanHalfSpace]; exact le_of_lt hz3)
  refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_) <;> rw [Subsingleton.elim i 0]
  · show lift a' ((z.1 0 : ℝ) : S1) = z.1 0 + vec1 (-⌊q.1 0 - a'⌋) 0
    rw [hz1, vec1_apply]; ring
  · show lift b' ((((𝓡∂ 1).symm z.2).1 0 + b - 1 : ℝ) : S1) - b' + 1 =
      z.2 0 + vec1 (b - 1 - ⌊q.2.1 0 + b - 1 - b'⌋ - b' + 1) 0
    rw [e2, hz2, vec1_apply]; ring

instance : IsManifold (𝓑 1) ∞ Torus := isManifold_of_contDiffOn _ _ _ fun e e' he he' => by
  rcases he with ⟨a, b, rfl⟩
  rcases he' with ⟨a', b', rfl⟩
  intro z hz
  obtain ⟨hz1, hz2⟩ := hz
  rw [OpenPartialHomeomorph.trans_source] at hz1
  obtain ⟨c, hc⟩ := chart_trans_eventually a b a' b' _ hz1.1 hz1.2
  rw [(𝓑 1).right_inv hz2] at hc
  exact (((contDiff_id.add contDiff_const : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 1) ×
    EuclideanSpace ℝ (Fin 1) => w + c)).contDiffAt.congr_of_eventuallyEq hc).contDiffWithinAt

theorem fderivWithin_chart (x y z : Torus) (hx : z ∈ (chartAt HH x).source)
    (hy : z ∈ (chartAt HH y).source) :
    fderivWithin ℝ ((chartAt HH y).extend (𝓑 1) ∘ ((chartAt HH x).extend (𝓑 1)).symm)
      (range (𝓑 1)) ((chartAt HH x).extend (𝓑 1) z) = ContinuousLinearMap.id ℝ _ := by
  have hq : chartAt HH x z ∈ (chartAt HH x).target := (chartAt HH x).map_source hx
  have hq' : (chartAt HH x).symm (chartAt HH x z) ∈ (chartAt HH y).source := by
    rw [(chartAt HH x).left_inv hx]; exact hy
  obtain ⟨c, hc⟩ := chart_trans_eventually (lift 0 x.1 + 1 / 2) (lift 0 x.2 + 1 / 2)
    (lift 0 y.1 + 1 / 2) (lift 0 y.2 + 1 / 2) _ hq hq'
  have hpos : 0 < ((𝓑 1) (chartAt HH x z)).2 0 := lt_trans zero_lt_one hq.2.1
  show fderivWithin ℝ (𝓑 1 ∘ ((chartAt HH x).symm ≫ₕ chartAt HH y) ∘ (𝓑 1).symm)
    (range (𝓑 1)) ((𝓑 1) (chartAt HH x z)) = _
  rw [fderivWithin_of_mem_nhds (range_mem_nhds _ hpos)]
  exact hc.fderiv_eq.trans (by rw [fderiv_add_const, fderiv_fun_id])

theorem torus_isInteriorPoint (p : Torus) : (𝓑 1).IsInteriorPoint p := by
  refine mem_interior_iff_mem_nhds.2 (range_mem_nhds _ ?_)
  show 0 < lift (lift 0 p.2 + 1 / 2) p.2 - (lift 0 p.2 + 1 / 2) + 1
  linarith [(lift_mem (lift 0 p.2 + 1 / 2) p.2).1]

theorem torus_notMem_boundary (p : Torus) : p ∉ (𝓑 1).boundary Torus :=
  ((𝓑 1).isInteriorPoint_iff_not_isBoundaryPoint p).1 (torus_isInteriorPoint p)

def e0 : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
  Module.finBasisOfFinrankEq ℝ _ (by rw [Module.finrank_prod, finrank_euclideanSpace_fin])

def torusOrientation : TangentOrientation (𝓑 1) Torus 2 where
  toFun x := (e0 : Module.Basis (Fin 2) ℝ (TangentSpace (𝓑 1) x)).orientation
  exists_frame x₀ := by
    refine ⟨(chartAt HH x₀).source,
      (chartAt HH x₀).open_source.mem_nhds (mem_chart_source HH x₀),
      fun i x => Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
        (E := TangentSpace (𝓑 1)) x (e0 i), fun i x₁ _ => ?_, true,
      fun x _ => ⟨e0, fun i => ⟨rfl, rfl⟩, iff_of_true rfl rfl⟩⟩
    refine ContinuousAt.continuousWithinAt ?_
    rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨continuousAt_id, (continuousAt_const (y := e0 i)).congr ?_⟩
    filter_upwards [(chartAt HH x₁).open_source.mem_nhds (mem_chart_source HH x₁)] with x hx
    rw [TangentBundle.trivializationAt_apply]
    dsimp only
    rw [fderivWithin_chart x x₁ x (mem_chart_source HH x) hx]
    rfl

def torus : ColoredSurface C where
  carrier := Torus
  orientation := torusOrientation
  circle := PEmpty
  basepoint c := isEmptyElim c
  basepoint_mem c := isEmptyElim c
  existsUnique_basepoint y hy := (torus_notMem_boundary y hy).elim
  sign c := isEmptyElim c
  color c := isEmptyElim c

def torusVec : ColoredSurface (ModuleCat.{0} ℂ) := torus _

end QT.Witnesses.AlgebraicTopology.TQFT.ModularFunctor.Unitary
