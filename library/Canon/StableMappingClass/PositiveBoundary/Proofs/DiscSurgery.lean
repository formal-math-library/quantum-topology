import Canon.Bridge.Proofs.HigherBord.Smoothing.Partition
import Canon.CobordismProgram.Submanifolds.Proofs.Confined
import Canon.Lemmas.StableMappingClass.PositiveBoundary.SurgeryStages
import Canon.StableMappingClass.PositiveBoundary.Proofs.Sheets
import Canon.StableMappingClass.PositiveBoundary.Proofs.Superlevel

/-!
# Surgery on finitely many discs in a family

A family of members in a space with two spare directions, one along which the height rises and one
of constant height, has finitely many disjoint discs with weights.  The surgery of the weights
moves the points of the discs along the spare directions as in the two stages: up to weight one
half the disc is flattened, the main sheet dips and a trough comes down; from one half on the
inner cylinder is joined to the main sheet, which then rises to infinity.  With a fixed set of
discs in the first stage the result is made of disjoint escaping sheets.

## Main definitions

* `StableMappingClass.PositiveBoundary.SpareAxes r`: the projection and the two directions.
* `StableMappingClass.PositiveBoundary.DiscFamily v ι`: the discs, their levels and weights.
* `StableMappingClass.PositiveBoundary.DiscFamily.surgery`: the members after surgery.

## Main results

* `StableMappingClass.PositiveBoundary.DiscFamily.isSheets`: each stage is made of disjoint
  escaping sheets.
-/

open Set Filter Canon.Bordism CobordismProgram.Submanifolds
open scoped Topology ContDiff

noncomputable section

namespace StableMappingClass.PositiveBoundary

open Profile

/-- A function jointly smooth in the variables and parameters, evaluated at variables smooth
along fibres and parameters continuous, is smooth along fibres. -/
theorem isSmoothAlongFibres_eval {E F V G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {P : Type*} [TopologicalSpace P]
    {g : F × V → G} {W : Set (F × V)} (hW : IsOpen W) (hg : ContDiffOn ℝ ∞ g W)
    {φ : E × P → F} {U : Set (E × P)} (hU : IsOpen U) (hφ : IsSmoothAlongFibres φ U)
    {p : P → V} (hp : Continuous p) (hmap : ∀ q ∈ U, (φ q, p q.2) ∈ W) :
    IsSmoothAlongFibres (fun q => g (φ q, p q.2)) U :=
  ((IsSmoothAlongFibres.of_contDiffOn_prod hW hg).pullback hp).comp hφ hU
    (hW.preimage (continuous_fst.prodMk (hp.comp continuous_snd))) hmap

variable {r : ℕ}

/-- A projection to the members, a direction along which the height rises at unit speed and a
direction of constant height, both killed by the projection. -/
structure SpareAxes (r : ℕ) where
  /-- The projection. -/
  proj : EuclideanSpace ℝ (Fin (r + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (r + 1))
  /-- The rising direction. -/
  rise : EuclideanSpace ℝ (Fin (r + 1))
  /-- The direction of constant height. -/
  side : EuclideanSpace ℝ (Fin (r + 1))
  proj_rise : proj rise = 0
  proj_side : proj side = 0
  height_rise : rise 0 = 1
  height_side : side 0 = 0
  side_ne_zero : side ≠ 0

/-- The move by a change of height and a change of side. -/
def SpareAxes.move (X : SpareAxes r) (a b : ℝ) : EuclideanSpace ℝ (Fin (r + 1)) :=
  a • X.rise + b • X.side

/-- A move changes the height by its first entry. -/
theorem SpareAxes.move_zero_apply (X : SpareAxes r) (a b : ℝ) : X.move a b 0 = a := by
  simp [move, X.height_rise, X.height_side]

/-- The projection kills moves. -/
theorem SpareAxes.proj_move (X : SpareAxes r) (a b : ℝ) : X.proj (X.move a b) = 0 := by
  simp [move, X.proj_rise, X.proj_side]

/-- Moves are equal only with equal entries. -/
theorem SpareAxes.move_inj (X : SpareAxes r) {a b a' b' : ℝ} (h : X.move a b = X.move a' b') :
    a = a' ∧ b = b' := by
  have ha : a = a' := by
    have := congrArg (fun e : EuclideanSpace ℝ (Fin (r + 1)) => e 0) h
    simpa [X.move_zero_apply] using this
  subst ha
  exact ⟨rfl, smul_left_injective ℝ X.side_ne_zero (add_left_cancel h)⟩

/-- Moves of large rise are large. -/
theorem SpareAxes.abs_le_norm_move (X : SpareAxes r) (a b : ℝ) : |a| ≤ ‖X.move a b‖ := by
  have := PiLp.norm_apply_le (X.move a b) (0 : Fin (r + 1))
  rwa [X.move_zero_apply, Real.norm_eq_abs] at this

variable {D : FieldKind (EuclideanSpace ℝ (Fin (r + 1)))} {P : Type} [TopologicalSpace P]

/-- Finitely many weighted discs in a family: on an open domain a squared radius smooth along
fibres, a level of flattening, and a weight which vanishes off a set of valid parameters over
which the discs, of squared radius at most `4`, are closed and disjoint in the members. -/
structure DiscFamily (v : P → Member D) (ι : Type) where
  /-- The weight of each disc. -/
  weight : ι → P → ℝ
  /-- The level to which each disc is flattened. -/
  level : ι → P → ℝ
  /-- The valid parameters. -/
  valid : ι → Set P
  /-- The domain of the squared radius. -/
  dom : ι → Set (EuclideanSpace ℝ (Fin (r + 1)) × P)
  /-- The squared radius. -/
  radius : ι → EuclideanSpace ℝ (Fin (r + 1)) × P → ℝ
  continuous_weight : ∀ x, Continuous (weight x)
  weight_mem : ∀ x s, weight x s ∈ Icc (0 : ℝ) 1
  weight_eq_zero : ∀ x s, s ∉ valid x → weight x s = 0
  continuous_level : ∀ x, Continuous (level x)
  isOpen_dom : ∀ x, IsOpen (dom x)
  isSmooth_radius : ∀ x, IsSmoothAlongFibres (radius x) (dom x)
  radius_nonneg : ∀ x, ∀ q ∈ dom x, 0 ≤ radius x q
  isClosed_core : ∀ x, IsClosed {q ∈ dom x | q.2 ∈ valid x ∧ radius x q ≤ 4}
  disjoint : ∀ x y, ∀ q ∈ familyGraph v, q ∈ {q ∈ dom x | q.2 ∈ valid x ∧ radius x q ≤ 4} →
    q ∈ {q ∈ dom y | q.2 ∈ valid y ∧ radius y q ≤ 4} → x = y

variable {v : P → Member D} {ι : Type} (X : SpareAxes r)

namespace DiscFamily

variable (K : DiscFamily v ι) (A : Set ι) (x : ι)
  (q : EuclideanSpace ℝ (Fin (r + 1)) × P)

/-- The disc of squared radius at most `4` over the valid parameters. -/
def core : Set (EuclideanSpace ℝ (Fin (r + 1)) × P) :=
  {q ∈ K.dom x | q.2 ∈ K.valid x ∧ K.radius x q ≤ 4}

/-- The difference of the level of a disc and the height. -/
def gap : ℝ := K.level x q.2 - q.1 0

open Classical in
/-- The rise of the main sheet at one disc; the discs in `A` are in the first stage. -/
def riseTerm : ℝ :=
  if q ∈ K.dom x then
    if x ∈ A then earlyUp (dipParam (K.weight x q.2)) (K.radius x q) (K.gap x q)
    else lateUp (joinParam (K.weight x q.2)) (K.radius x q) (K.gap x q)
  else 0

open Classical in
/-- The side position of the main sheet at one disc. -/
def sideTerm : ℝ :=
  if q ∈ K.dom x ∧ x ∉ A then lateSide (joinParam (K.weight x q.2)).1 (K.radius x q) else 0

open Classical in
/-- The parameter of the trough. -/
def troughAt (s : P) : ℝ := if x ∈ A then troughParam (K.weight x s) else 1

open Classical in
/-- Where the main sheet is defined at one disc. -/
def mainCond (σ : ℝ) (s : P) : Prop :=
  if x ∈ A then (dipParam (K.weight x s)).2.2 < σ
  else 1 < σ ∧ (σ ≠ 2 ∨ 0 < (joinParam (K.weight x s)).2)

open Classical in
/-- Where the trough is defined at one disc. -/
def troughCond (σ : ℝ) (s : P) : Prop :=
  if x ∈ A then 0 < troughParam (K.weight x s) ∧ 1 < σ ∧ σ < 3 ∧
    (troughParam (K.weight x s) < 1 ∨ σ ≠ 2)
  else 2 < σ ∧ σ < 3

variable [Fintype ι]

/-- The sheets: the main sheet and a trough for each disc. -/
def sheet : Option ι → EuclideanSpace ℝ (Fin (r + 1)) × P → EuclideanSpace ℝ (Fin (r + 1))
  | none => fun q => X.move (∑ x, K.riseTerm A x q) (∑ x, K.sideTerm A x q)
  | some x => fun q => X.move (K.gap x q + trough (K.troughAt A x q.2) (K.radius x q)) 1

/-- The domains of the sheets. -/
def domain : Option ι → Set (EuclideanSpace ℝ (Fin (r + 1)) × P)
  | none => {q | ∀ x, q ∈ K.core x → K.mainCond A x (K.radius x q) q.2}
  | some x => {q ∈ K.dom x | K.troughCond A x (K.radius x q) q.2}

/-- The members after the surgery with the discs in `A` in the first stage. -/
abbrev surgeryWith (s : P) : Member D :=
  sheetsFamily v X.proj (K.sheet X A) (K.domain A) s

/-- The members after surgery. -/
def surgery (s : P) : Member D :=
  K.surgeryWith X {x | K.weight x s ≤ 1 / 2} s

omit [Fintype ι]

/-- Two stages agree with the weights. -/
def IsStaged : Prop :=
  ∀ x s, (x ∈ A → K.weight x s ≤ 1 / 2) ∧ (x ∉ A → 1 / 2 ≤ K.weight x s)

variable {A x q} {K} (hA : K.IsStaged A)

include hA

/-- A disc in the second stage is valid everywhere. -/
theorem IsStaged.valid (hx : x ∉ A) (s : P) : s ∈ K.valid x := by
  by_contra h
  have := (hA x s).2 hx
  rw [K.weight_eq_zero x s h] at this
  norm_num at this

/-- Off the disc nothing moves. -/
theorem riseTerm_eq_zero (hq : q ∉ K.core x) : K.riseTerm A x q = 0 := by
  unfold riseTerm
  split_ifs with hd hx
  · by_cases hv : q.2 ∈ K.valid x
    · have hσ : 4 < K.radius x q := not_le.1 fun h => hq ⟨hd, hv, h⟩
      simp [earlyUp, dip, flat_of_ge hσ.le, cut_of_ge (show (3 : ℝ) ≤ K.radius x q by linarith)]
    · simp [K.weight_eq_zero x _ hv, dipParam_zero, earlyUp, dip]
  · have hσ : 4 < K.radius x q := not_le.1 fun h => hq ⟨hd, hA.valid hx q.2, h⟩
    simp [lateUp, flat_of_ge hσ.le, join_of_ge (show (2 : ℝ) ≤ K.radius x q by linarith),
      cut_of_ge (show (3 : ℝ) ≤ K.radius x q by linarith)]
  · rfl

/-- Off the disc nothing moves aside. -/
theorem sideTerm_eq_zero (hq : q ∉ K.core x) : K.sideTerm A x q = 0 := by
  unfold sideTerm
  split_ifs with hd
  · have hσ : 4 < K.radius x q := not_le.1 fun h => hq ⟨hd.1, hA.valid hd.2 q.2, h⟩
    simp [lateSide, not_lt.2 (show (2 : ℝ) ≤ K.radius x q by linarith)]
  · rfl

/-- A point of a trough is on its disc. -/
theorem core_of_troughCond (hd : q ∈ K.dom x) (h : K.troughCond A x (K.radius x q) q.2) :
    q ∈ K.core x := by
  unfold troughCond at h
  refine ⟨hd, ?_, ?_⟩
  · split_ifs at h with hx
    · by_contra hv
      rw [K.weight_eq_zero x _ hv] at h
      norm_num [troughParam, clamp_of_nonpos] at h
    · exact hA.valid hx q.2
  · split_ifs at h with hx
    · linarith [h.2.2.1]
    · linarith [h.2]

omit hA

/-- The difference of level and height is smooth along fibres. -/
theorem isSmooth_gap {U : Set (EuclideanSpace ℝ (Fin (r + 1)) × P)} (hU : IsOpen U) :
    IsSmoothAlongFibres (K.gap x) U :=
  isSmoothAlongFibres_eval (g := fun z : ℝ × ℝ => z.2 - z.1) isOpen_univ
    (contDiff_snd.sub contDiff_fst).contDiffOn hU
    (IsSmoothAlongFibres.of_contDiff (g := fun e : EuclideanSpace ℝ (Fin (r + 1)) => e 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (r + 1))).contDiff)
    (K.continuous_level x) fun _ _ => trivial

/-- The squared radius and the gap together are smooth along fibres. -/
theorem isSmooth_radius_gap {U : Set (EuclideanSpace ℝ (Fin (r + 1)) × P)} (hU : IsOpen U)
    (hUd : U ⊆ K.dom x) : IsSmoothAlongFibres (fun q => (K.radius x q, K.gap x q)) U :=
  isSmoothAlongFibres_iff_forall.2 fun k =>
    ((((K.isSmooth_radius x).mono hUd).contDiffAlongFibres k)).prodMk
      ((isSmooth_gap hU).contDiffAlongFibres k)

/-- The radius, on an open set where it satisfies an open condition with the parameters. -/
theorem isOpen_radius_mem {V : Type} [TopologicalSpace V] {p : P → V} (hp : Continuous p)
    {W : Set (ℝ × V)} (hW : IsOpen W) :
    IsOpen {q ∈ K.dom x | (K.radius x q, p q.2) ∈ W} :=
  (((K.isSmooth_radius x).continuousOn.prodMk
      (hp.comp continuous_snd).continuousOn).isOpen_inter_preimage
    (K.isOpen_dom x) hW)

/-- Parameters of dipping vary continuously. -/
theorem continuous_dipParam_weight : Continuous fun s => dipParam (K.weight x s) :=
  continuous_dipParam.comp (K.continuous_weight x)

/-- Parameters of joining vary continuously. -/
theorem continuous_joinParam_weight : Continuous fun s => joinParam (K.weight x s) :=
  continuous_joinParam.comp (K.continuous_weight x)

/-- The parameter of the trough varies continuously. -/
theorem continuous_troughAt : Continuous (K.troughAt A x) := by
  unfold troughAt
  split_ifs with hx
  · exact continuous_troughParam.comp (K.continuous_weight x)
  · exact continuous_const

/-- Where the main sheet is defined at a disc is open in its domain. -/
theorem isOpen_mainCond : IsOpen {q ∈ K.dom x | K.mainCond A x (K.radius x q) q.2} := by
  unfold mainCond
  split_ifs with hx
  · exact isOpen_radius_mem (continuous_snd.snd.comp continuous_dipParam_weight)
      (W := {z : ℝ × ℝ | z.2 < z.1}) (isOpen_lt continuous_snd continuous_fst)
  · exact isOpen_radius_mem (continuous_snd.comp continuous_joinParam_weight)
      (W := {z : ℝ × ℝ | 1 < z.1 ∧ (z.1 ≠ 2 ∨ 0 < z.2)})
      ((isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_ne_fun continuous_fst continuous_const).union
          (isOpen_lt continuous_const continuous_snd)))

/-- The rise at a disc is smooth along fibres where the main sheet is defined on its domain. -/
theorem isSmooth_riseTerm_dom :
    IsSmoothAlongFibres (K.riseTerm A x) {q ∈ K.dom x | K.mainCond A x (K.radius x q) q.2} := by
  classical
  by_cases hx : x ∈ A
  · have hW : IsOpen {z : (ℝ × ℝ) × ℝ × ℝ × ℝ | z.2.2.2 < z.1.1} :=
      isOpen_lt (f := fun z : (ℝ × ℝ) × ℝ × ℝ × ℝ => z.2.2.2)
        (g := fun z : (ℝ × ℝ) × ℝ × ℝ × ℝ => z.1.1) (by fun_prop) (by fun_prop)
    refine (isSmoothAlongFibres_eval (g := fun z : (ℝ × ℝ) × ℝ × ℝ × ℝ => earlyUp z.2 z.1.1 z.1.2)
      (p := fun s => dipParam (K.weight x s)) hW contDiffOn_earlyUp isOpen_mainCond
      (isSmooth_radius_gap isOpen_mainCond fun q hq => hq.1) continuous_dipParam_weight
        fun q hq => ?_).congr isOpen_mainCond fun q hq => ?_
    · exact (by simpa [mainCond, hx] using hq.2 : _)
    · rw [riseTerm, if_pos hq.1, if_pos hx]
  refine IsSmoothAlongFibres.of_local fun q hq => ?_
  have hcond : 1 < K.radius x q ∧ (K.radius x q ≠ 2 ∨ 0 < (joinParam (K.weight x q.2)).2) := by
    simpa [mainCond, hx] using hq.2
  have hW : IsOpen {z : (ℝ × ℝ) × ℝ × ℝ | 1 < z.1.1 ∧ z.1.1 ≠ 2 ∧
      0 < z.2.2 + (z.1.1 - 2) ^ 2} :=
    (isOpen_lt continuous_const continuous_fst.fst).inter
      ((isOpen_ne_fun continuous_fst.fst continuous_const).inter
        (isOpen_lt continuous_const
          (continuous_snd.snd.add ((continuous_fst.fst.sub continuous_const).pow 2))))
  rcases hcond.2 with h2 | hk
  · let N := {q ∈ K.dom x | (K.radius x q, ()) ∈ {z : ℝ × Unit | 1 < z.1 ∧ z.1 ≠ 2}}
    have hN : IsOpen N := isOpen_radius_mem continuous_const
      ((isOpen_lt continuous_const continuous_fst).inter
        (isOpen_ne_fun continuous_fst continuous_const))
    refine ⟨N, hN, ⟨hq.1, hcond.1, h2⟩, ?_⟩
    refine (isSmoothAlongFibres_eval (g := fun z : (ℝ × ℝ) × ℝ × ℝ => lateUp z.2 z.1.1 z.1.2)
      (p := fun s => joinParam (K.weight x s)) hW contDiffOn_lateUp hN
      (isSmooth_radius_gap hN fun q hq => hq.1) continuous_joinParam_weight
        fun q hq => ⟨hq.2.1, hq.2.2, ?_⟩).congr hN fun q hq => ?_
    · exact add_pos_of_nonneg_of_pos (clamp_mem _).1
        (pow_pos (sq_pos_of_ne_zero (sub_ne_zero.2 hq.2.2)) 1 |>.trans_le (le_of_eq (pow_one _)))
    · rw [riseTerm, if_pos hq.1, if_neg hx]
  · let N := {q ∈ K.dom x | (K.radius x q, (joinParam (K.weight x q.2)).2) ∈
      {z : ℝ × ℝ | 1 < z.1 ∧ 0 < z.2}}
    have hN : IsOpen N := isOpen_radius_mem (continuous_snd.comp continuous_joinParam_weight)
      ((isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt continuous_const continuous_snd))
    refine ⟨N, hN, ⟨hq.1, hcond.1, hk⟩, ?_⟩
    have hW' : IsOpen {z : (ℝ × ℝ) × ℝ × ℝ | 1 < z.1.1 ∧ 0 < z.2.2} :=
      (isOpen_lt continuous_const continuous_fst.fst).inter
        (isOpen_lt continuous_const continuous_snd.snd)
    refine (isSmoothAlongFibres_eval
      (g := fun z : (ℝ × ℝ) × ℝ × ℝ => lateUp (1, z.2.2) z.1.1 z.1.2)
      (p := fun s => joinParam (K.weight x s)) hW' contDiffOn_lateUp_one hN
      (isSmooth_radius_gap hN fun q hq => hq.1) continuous_joinParam_weight
        fun q hq => ⟨hq.2.1, hq.2.2⟩).congr hN fun q hq => ?_
    rw [riseTerm, if_pos hq.1, if_neg hx]
    dsimp only
    rw [show joinParam (K.weight x q.2) = (1, (joinParam (K.weight x q.2)).2) from
      Prod.ext (joinParam_of_join hq.2.2) rfl]

/-- The side position at a disc is smooth along fibres where the main sheet is defined on its
domain. -/
theorem isSmooth_sideTerm_dom :
    IsSmoothAlongFibres (K.sideTerm A x) {q ∈ K.dom x | K.mainCond A x (K.radius x q) q.2} := by
  classical
  have hO := isOpen_mainCond (K := K) (A := A) (x := x)
  by_cases hx : x ∈ A
  · exact (HigherBord.isSmoothAlongFibres_const (0 : ℝ)).congr hO fun q _ => by
      simp [sideTerm, hx]
  refine IsSmoothAlongFibres.of_local fun q hq => ?_
  have hcond : 1 < K.radius x q ∧ (K.radius x q ≠ 2 ∨ 0 < (joinParam (K.weight x q.2)).2) := by
    simpa [mainCond, hx] using hq.2
  have hpull : ∀ {N : Set (EuclideanSpace ℝ (Fin (r + 1)) × P)}, IsOpen N →
      IsSmoothAlongFibres (fun q => 1 - (joinParam (K.weight x q.2)).1) N := fun hN =>
    isSmoothAlongFibres_eval (g := fun z : ℝ × ℝ => 1 - z.2) isOpen_univ
      (contDiff_const.sub contDiff_snd).contDiffOn hN
      (HigherBord.isSmoothAlongFibres_const (0 : ℝ))
      (continuous_fst.comp continuous_joinParam_weight) fun _ _ => trivial
  rcases hcond.2 with h2 | hk
  · rcases h2.lt_or_gt with h | h
    · let N := {q ∈ K.dom x | (K.radius x q, ()) ∈ {z : ℝ × Unit | z.1 < 2}}
      have hN : IsOpen N :=
        isOpen_radius_mem continuous_const (isOpen_lt continuous_fst continuous_const)
      exact ⟨N, hN, ⟨hq.1, h⟩, (hpull hN).congr hN fun q hq => by
        rw [sideTerm, if_pos ⟨hq.1, hx⟩, lateSide, if_pos (show K.radius x q < 2 from hq.2)]⟩
    · let N := {q ∈ K.dom x | (K.radius x q, ()) ∈ {z : ℝ × Unit | 2 < z.1}}
      have hN : IsOpen N :=
        isOpen_radius_mem continuous_const (isOpen_lt continuous_const continuous_fst)
      exact ⟨N, hN, ⟨hq.1, h⟩,
          (HigherBord.isSmoothAlongFibres_const (0 : ℝ)).congr hN fun q hq => by
        rw [sideTerm, if_pos ⟨hq.1, hx⟩, lateSide,
          if_neg (not_lt.2 (show 2 < K.radius x q from hq.2).le)]⟩
  · let N := {q ∈ K.dom x | (K.radius x q, (joinParam (K.weight x q.2)).2) ∈
      {z : ℝ × ℝ | 0 < z.2}}
    have hN : IsOpen N := isOpen_radius_mem (continuous_snd.comp continuous_joinParam_weight)
      (isOpen_lt continuous_const continuous_snd)
    exact ⟨N, hN, ⟨hq.1, hk⟩, (HigherBord.isSmoothAlongFibres_const (0 : ℝ)).congr hN fun q hq => by
      simp [sideTerm, hq.1, hx, lateSide, joinParam_of_join (show 0 < _ from hq.2)]⟩

/-- The rise at a disc is smooth along fibres where the main sheet is defined. -/
theorem isSmooth_term (T : ι → EuclideanSpace ℝ (Fin (r + 1)) × P → ℝ)
    (hdom : IsSmoothAlongFibres (T x) {q ∈ K.dom x | K.mainCond A x (K.radius x q) q.2})
    (hzero : ∀ q, q ∉ K.core x → T x q = 0) : IsSmoothAlongFibres (T x) (K.domain A none) := by
  refine IsSmoothAlongFibres.of_local fun q hq => ?_
  by_cases hc : q ∈ K.core x
  · exact ⟨_, isOpen_mainCond, ⟨hc.1, hq x hc⟩, hdom⟩
  · exact ⟨_, (K.isClosed_core x).isOpen_compl, hc,
      (HigherBord.isSmoothAlongFibres_const (0 : ℝ)).congr (K.isClosed_core x).isOpen_compl hzero⟩

variable [Fintype ι]

/-- The domains of the sheets are open. -/
theorem isOpen_domain : ∀ i, IsOpen (K.domain A i)
  | none => by
    rw [show K.domain A none = ⋂ x, ({q ∈ K.dom x | K.mainCond A x (K.radius x q) q.2} ∪
        (K.core x)ᶜ) by
      ext q
      simp only [domain, mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff]
      exact forall_congr' fun x => ⟨fun h => (em (q ∈ K.core x)).imp (fun hc => ⟨hc.1, h hc⟩) id,
        fun h hc => h.elim And.right fun h => absurd hc h⟩]
    exact isOpen_iInter_of_finite fun x => isOpen_mainCond.union (K.isClosed_core x).isOpen_compl
  | some x => by
    show IsOpen {q ∈ K.dom x | K.troughCond A x (K.radius x q) q.2}
    unfold troughCond
    split_ifs with hx
    · exact isOpen_radius_mem (continuous_troughParam.comp (K.continuous_weight x))
        (W := {z : ℝ × ℝ | 0 < z.2 ∧ 1 < z.1 ∧ z.1 < 3 ∧ (z.2 < 1 ∨ z.1 ≠ 2)})
        ((isOpen_lt continuous_const continuous_snd).inter
          ((isOpen_lt continuous_const continuous_fst).inter
            ((isOpen_lt continuous_fst continuous_const).inter
              ((isOpen_lt continuous_snd continuous_const).union
                (isOpen_ne_fun continuous_fst continuous_const)))))
    · exact isOpen_radius_mem continuous_const (p := fun _ => ())
        (W := {z : ℝ × Unit | 2 < z.1 ∧ z.1 < 3})
        ((isOpen_lt continuous_const continuous_fst).inter
          (isOpen_lt continuous_fst continuous_const))

omit [Fintype ι] in
/-- The parameter of the trough on its domain. -/
theorem troughAt_spec (h : K.troughCond A x (K.radius x q) q.2) :
    0 < K.troughAt A x q.2 ∧ K.troughAt A x q.2 ≤ 1 ∧ 1 < K.radius x q ∧ K.radius x q < 3 ∧
      0 < 1 - K.troughAt A x q.2 + (K.radius x q - 2) ^ 2 := by
  unfold troughCond at h
  unfold troughAt
  split_ifs at h ⊢ with hx
  · obtain ⟨h0, h1, h3, h2⟩ := h
    refine ⟨h0, (clamp_mem _).2, h1, h3, ?_⟩
    rcases h2 with h2 | h2
    · exact add_pos_of_pos_of_nonneg (sub_pos.2 h2) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 (clamp_mem _).2)
        (sq_pos_of_ne_zero (sub_ne_zero.2 h2))
  · exact ⟨one_pos, le_rfl, by linarith [h.1], h.2,
      by rw [sub_self, zero_add]; exact pow_pos (sub_pos.2 h.1) 2⟩

/-- The sheets are smooth along fibres. -/
theorem isSmooth_sheet (hA : K.IsStaged A) :
    ∀ i, IsSmoothAlongFibres (K.sheet X A i) (K.domain A i)
  | none => by
    refine IsSmoothAlongFibres.add ?_ ?_
    · exact HigherBord.isSmoothAlongFibres_smul (isOpen_domain _)
        (HigherBord.isSmoothAlongFibres_sum _ fun x _ =>
          isSmooth_term _ isSmooth_riseTerm_dom fun q => riseTerm_eq_zero hA)
        (HigherBord.isSmoothAlongFibres_const X.rise)
    · exact HigherBord.isSmoothAlongFibres_smul (isOpen_domain _)
        (HigherBord.isSmoothAlongFibres_sum _ fun x _ =>
          isSmooth_term _ isSmooth_sideTerm_dom fun q => sideTerm_eq_zero hA)
        (HigherBord.isSmoothAlongFibres_const X.side)
  | some x => by
    refine IsSmoothAlongFibres.add ?_ ?_
    · refine HigherBord.isSmoothAlongFibres_smul (isOpen_domain _) ?_
        (HigherBord.isSmoothAlongFibres_const X.rise)
      have hW : IsOpen {z : ℝ × ℝ | 0 < z.2 ∧ 1 < z.1 ∧ z.1 < 3 ∧
          0 < 1 - z.2 + (z.1 - 2) ^ 2} :=
        (isOpen_lt continuous_const continuous_snd).inter
          ((isOpen_lt continuous_const continuous_fst).inter
            ((isOpen_lt continuous_fst continuous_const).inter
              (isOpen_lt continuous_const ((continuous_const.sub continuous_snd).add
                ((continuous_fst.sub continuous_const).pow 2)))))
      exact (isSmooth_gap (isOpen_domain _)).add (isSmoothAlongFibres_eval hW
        (g := fun z : ℝ × ℝ => trough z.2 z.1) (p := K.troughAt A x)
        contDiffOn_trough (isOpen_domain (A := A) (some x)) ((K.isSmooth_radius x).mono fun q
          (hq : q ∈ {q ∈ K.dom x | K.troughCond A x (K.radius x q) q.2}) => hq.1)
        continuous_troughAt fun q
          (hq : q ∈ {q ∈ K.dom x | K.troughCond A x (K.radius x q) q.2}) =>
          ⟨(troughAt_spec hq.2).1, (troughAt_spec hq.2).2.2.1, (troughAt_spec hq.2).2.2.2.1,
            (troughAt_spec hq.2).2.2.2.2⟩)
    · exact HigherBord.isSmoothAlongFibres_const _

omit [Fintype ι] in
/-- A point of a member is on one disc only. -/
theorem eq_of_core (hq : q ∈ familyGraph v) {y : ι} (hx : q ∈ K.core x) (hy : q ∈ K.core y) :
    x = y :=
  K.disjoint x y q hq hx hy

/-- On a disc only its own terms count. -/
theorem sum_riseTerm (hA : K.IsStaged A) (hq : q ∈ familyGraph v) (hx : q ∈ K.core x) :
    ∑ y, K.riseTerm A y q = K.riseTerm A x q :=
  Finset.sum_eq_single x (fun _ _ hy => riseTerm_eq_zero hA fun hc => hy (eq_of_core hq hc hx))
    fun h => absurd (Finset.mem_univ x) h

/-- On a disc only its own side term counts. -/
theorem sum_sideTerm (hA : K.IsStaged A) (hq : q ∈ familyGraph v) (hx : q ∈ K.core x) :
    ∑ y, K.sideTerm A y q = K.sideTerm A x q :=
  Finset.sum_eq_single x (fun _ _ hy => sideTerm_eq_zero hA fun hc => hy (eq_of_core hq hc hx))
    fun h => absurd (Finset.mem_univ x) h

/-- The sheets are disjoint over the members. -/
theorem sheet_disjoint (hA : K.IsStaged A) : ∀ i j, ∀ q ∈ familyGraph v, q ∈ K.domain A i →
    q ∈ K.domain A j → K.sheet X A i q = K.sheet X A j q → i = j := by
  have key : ∀ x, ∀ q ∈ familyGraph v, q ∈ K.domain A (some x) →
      K.sheet X A none q ≠ K.sheet X A (some x) q := by
    intro x q hq hd h
    have hc := core_of_troughCond hA hd.1 hd.2
    have hside := (X.move_inj h).2
    rw [sum_sideTerm hA hq hc] at hside
    by_cases hx : x ∈ A
    · simp [sideTerm, hx] at hside
    · have hcond : 2 < K.radius x q := by
        have := hd.2
        simp only [troughCond, if_neg hx] at this
        exact this.1
      simp [sideTerm, hx, hd.1, lateSide, not_lt.2 hcond.le] at hside
  rintro (_ | x) (_ | y) q hq hi hj h
  · rfl
  · exact absurd h (key y q hq hj)
  · exact absurd h.symm (key x q hq hi)
  · exact congrArg some
      (eq_of_core hq (core_of_troughCond hA hi.1 hi.2) (core_of_troughCond hA hj.1 hj.2))

omit [Fintype ι] in
/-- The squared radius and the gap tend to their values at a point of the domain. -/
theorem tendsto_radius_gap {q₀ : EuclideanSpace ℝ (Fin (r + 1)) × P} (hq₀ : q₀ ∈ K.dom x)
    {N : Set (EuclideanSpace ℝ (Fin (r + 1)) × P)} :
    Tendsto (K.radius x) (𝓝[N] q₀) (𝓝 (K.radius x q₀)) ∧
      Tendsto (K.gap x) (𝓝[N] q₀) (𝓝 (K.gap x q₀)) :=
  ⟨(((K.isSmooth_radius x).continuousOn.continuousAt
      ((K.isOpen_dom x).mem_nhds hq₀)).tendsto).mono_left nhdsWithin_le_nhds,
    ((((K.continuous_level x).comp continuous_snd).sub
      ((PiLp.continuous_apply 2 _ 0).comp continuous_fst)).tendsto q₀).mono_left nhdsWithin_le_nhds⟩

omit [Fintype ι] in
/-- Points near a point on a disc are off the other discs. -/
theorem eventually_core_only [Finite ι] {q₀ : EuclideanSpace ℝ (Fin (r + 1)) × P}
    (hq₀ : q₀ ∈ familyGraph v) (hxc : q₀ ∈ K.core x) :
    ∀ᶠ q in 𝓝 q₀, q ∈ K.dom x ∧ ∀ y, y ≠ x → q ∉ K.core y :=
  Filter.Eventually.and ((K.isOpen_dom x).mem_nhds hxc.1) (eventually_all.2 fun y => by
    by_cases hy : y = x
    · exact Eventually.of_forall fun _ h => absurd hy h
    · exact Filter.Eventually.mono ((K.isClosed_core y).isOpen_compl.mem_nhds
        fun hc => hy (eq_of_core hq₀ hc hxc)) fun _ h _ => h)

omit [Fintype ι] in
/-- The trough escapes at the ends of its domain. -/
theorem tendsto_trough_end (x : ι) {q₀ : EuclideanSpace ℝ (Fin (r + 1)) × P}
    (hq₀ : q₀ ∈ K.core x) (hn : q₀ ∉ K.domain A (some x))
    (hne : (𝓝[K.domain A (some x)] q₀).NeBot) :
    Tendsto (fun q => |K.gap x q + trough (K.troughAt A x q.2) (K.radius x q)|)
      (𝓝[K.domain A (some x)] q₀) atTop := by
  set l := 𝓝[K.domain A (some x)] q₀
  obtain ⟨hσ, hg⟩ : Tendsto (K.radius x) l (𝓝 (K.radius x q₀)) ∧
      Tendsto (K.gap x) l (𝓝 (K.gap x q₀)) := tendsto_radius_gap hq₀.1
  have hb : Tendsto (fun q => K.troughAt A x q.2) l (𝓝 (K.troughAt A x q₀.2)) :=
    ((continuous_troughAt.comp continuous_snd).tendsto q₀).mono_left nhdsWithin_le_nhds
  have hmem : ∀ᶠ q in l, q ∈ K.domain A (some x) := eventually_mem_nhdsWithin
  have hin : ∀ᶠ q in l, 1 < K.radius x q ∧ K.radius x q < 3 :=
    hmem.mono fun q hq => ⟨(troughAt_spec hq.2).2.2.1, (troughAt_spec hq.2).2.2.2.1⟩
  have h₁ : 1 ≤ K.radius x q₀ := ge_of_tendsto hσ (hin.mono fun q hq => hq.1.le)
  have h₃ : K.radius x q₀ ≤ 3 := le_of_tendsto hσ (hin.mono fun q hq => hq.2.le)
  have hb₁ : K.troughAt A x q₀.2 ≤ 1 :=
    le_of_tendsto hb (hmem.mono fun q hq => (troughAt_spec hq.2).2.1)
  have hb₀ : 0 ≤ K.troughAt A x q₀.2 :=
    ge_of_tendsto hb (hmem.mono fun q hq => (troughAt_spec hq.2).1.le)
  have htop : ∀ {f : EuclideanSpace ℝ (Fin (r + 1)) × P → ℝ}, Tendsto f l atTop →
      Tendsto (fun q => |K.gap x q + f q|) l atTop := fun hf =>
    tendsto_abs_atTop_atTop.comp (hg.add_atTop hf)
  rcases hb₀.lt_or_eq with hb0 | hb0
  swap
  · exact htop (tendsto_trough_start (hb0.symm ▸ hb) (hmem.mono fun q hq =>
      ⟨(troughAt_spec hq.2).1, (troughAt_spec hq.2).2.2.1, (troughAt_spec hq.2).2.2.2.1⟩))
  by_cases hp : K.radius x q₀ = 1 ∨ K.radius x q₀ = 3
  · exact htop (tendsto_trough_pole hb hb0 hb₁ hσ hp hin)
  rw [not_or] at hp
  have hlt₁ : 1 < K.radius x q₀ := h₁.lt_of_ne (Ne.symm hp.1)
  have hlt₃ : K.radius x q₀ < 3 := h₃.lt_of_ne hp.2
  obtain ⟨hb2, hσ2⟩ : K.troughAt A x q₀.2 = 1 ∧ K.radius x q₀ = 2 := by
    have hfail : ¬ K.troughCond A x (K.radius x q₀) q₀.2 := fun h => hn ⟨hq₀.1, h⟩
    unfold troughCond at hfail
    unfold troughAt at hb₁ hb0 ⊢
    by_cases hx : x ∈ A
    · simp only [if_pos hx] at hfail hb₁ hb0 ⊢
      simp only [hb0, hlt₁, hlt₃, true_and, not_or, not_lt, not_not] at hfail
      exact ⟨le_antisymm hb₁ hfail.1, hfail.2⟩
    · simp only [if_neg hx] at hfail ⊢
      have h2 : 2 ≤ K.radius x q₀ := ge_of_tendsto hσ (hmem.mono fun q hq => by
        have := hq.2
        simp only [troughCond, if_neg hx] at this
        exact this.1.le)
      exact ⟨trivial, le_antisymm (not_lt.1 fun h => hfail ⟨h, hlt₃⟩) h2⟩
  exact tendsto_abs_atBot_atTop.comp (hg.add_atBot
    (tendsto_trough_split (hb2 ▸ hb) (hσ2 ▸ hσ) (hmem.mono fun q hq =>
        (troughAt_spec hq.2).2.2.2.2)))

omit [Fintype ι] in
/-- In the first stage the rise of the main sheet escapes at the ends of its domain. -/
theorem tendsto_main_end_of_mem (x : ι) {q₀ : EuclideanSpace ℝ (Fin (r + 1)) × P}
    (hq₀ : q₀ ∈ K.core x) (hn : ¬ K.mainCond A x (K.radius x q₀) q₀.2)
    (hx : x ∈ A)
    (hne : (𝓝[{q ∈ K.dom x | K.mainCond A x (K.radius x q) q.2}] q₀).NeBot) :
    Tendsto (fun q => |K.riseTerm A x q|)
      (𝓝[{q ∈ K.dom x | K.mainCond A x (K.radius x q) q.2}] q₀) atTop := by
  classical
  set N := {q ∈ K.dom x | K.mainCond A x (K.radius x q) q.2}
  set l := 𝓝[N] q₀
  obtain ⟨hσ, hg⟩ : Tendsto (K.radius x) l (𝓝 (K.radius x q₀)) ∧
      Tendsto (K.gap x) l (𝓝 (K.gap x q₀)) := tendsto_radius_gap hq₀.1
  have hmem : ∀ᶠ q in l, q ∈ N := eventually_mem_nhdsWithin
  have hflat : Tendsto (fun q => flat (K.radius x q)) l (𝓝 (flat (K.radius x q₀))) :=
    (contDiff_flat.continuous.tendsto _).comp hσ
  have hp := ((continuous_dipParam_weight (K := K) (x := x)).comp continuous_snd).tendsto q₀
  |>.mono_left (nhdsWithin_le_nhds (s := N))
  have hcond : ∀ q ∈ N, (dipParam (K.weight x q.2)).2.2 < K.radius x q := fun q hq => by
    simpa [mainCond, hx] using hq.2
  have hle : K.radius x q₀ ≤ (dipParam (K.weight x q₀.2)).2.2 := by
    simpa [mainCond, hx] using hn
  have hge : (dipParam (K.weight x q₀.2)).2.2 ≤ K.radius x q₀ :=
    le_of_tendsto_of_tendsto (((continuous_snd.snd.tendsto _).comp hp)) hσ
      (hmem.mono fun q hq => (hcond q hq).le)
  obtain ⟨h1, hθ⟩ := dipParam_of_radius (u := K.weight x q₀.2)
    (by linarith [K.radius_nonneg x q₀ hq₀.1])
  have hd := tendsto_dip (θ := fun q => (dipParam (K.weight x q.2)).2.1)
    (ρ := fun q => (dipParam (K.weight x q.2)).2.2) hσ
    (by
      have := (continuous_snd.snd.tendsto _).comp hp
      dsimp only [Function.comp_apply] at this
      rwa [le_antisymm hge hle] at this)
    (by
      have := (continuous_snd.fst.tendsto _).comp hp
      dsimp only [Function.comp_apply] at this
      rwa [hθ] at this)
    (hle.trans (dipParam_radius_le _)) (hmem.mono hcond)
  refine (tendsto_abs_atBot_atTop.comp (((((continuous_fst.tendsto _).comp hp).mul hflat).mul
    hg).add_atBot (tendsto_neg_atTop_atBot.comp hd))).congr' (hmem.mono fun q hq => ?_)
  simp [riseTerm, hq.1, hx, earlyUp, sub_eq_add_neg]

omit [Fintype ι] in
/-- In the second stage the rise of the main sheet escapes at the ends of its domain. -/
theorem tendsto_main_end_of_notMem (x : ι) {q₀ : EuclideanSpace ℝ (Fin (r + 1)) × P}
    (hq₀ : q₀ ∈ K.core x) (hn : ¬ K.mainCond A x (K.radius x q₀) q₀.2)
    (hx : x ∉ A)
    (hne : (𝓝[{q ∈ K.dom x | K.mainCond A x (K.radius x q) q.2}] q₀).NeBot) :
    Tendsto (fun q => |K.riseTerm A x q|)
      (𝓝[{q ∈ K.dom x | K.mainCond A x (K.radius x q) q.2}] q₀) atTop := by
  classical
  set N := {q ∈ K.dom x | K.mainCond A x (K.radius x q) q.2}
  set l := 𝓝[N] q₀
  obtain ⟨hσ, hg⟩ : Tendsto (K.radius x) l (𝓝 (K.radius x q₀)) ∧
      Tendsto (K.gap x) l (𝓝 (K.gap x q₀)) := tendsto_radius_gap hq₀.1
  have hmem : ∀ᶠ q in l, q ∈ N := eventually_mem_nhdsWithin
  have hflat : Tendsto (fun q => flat (K.radius x q)) l (𝓝 (flat (K.radius x q₀))) :=
    (contDiff_flat.continuous.tendsto _).comp hσ
  have hp := ((continuous_joinParam_weight (K := K) (x := x)).comp continuous_snd).tendsto q₀
    |>.mono_left (nhdsWithin_le_nhds (s := N))
  have hcond : ∀ q ∈ N, 1 < K.radius x q ∧
      (K.radius x q ≠ 2 ∨ 0 < (joinParam (K.weight x q.2)).2) := fun q hq => by
    simpa [mainCond, hx] using hq.2
  have hc : ∀ᶠ q in l, (joinParam (K.weight x q.2)).1 ∈ Icc (0 : ℝ) 1 :=
    Eventually.of_forall fun q => clamp_mem _
  have heq : ∀ q ∈ N, flat (K.radius x q) * K.gap x q +
      join (joinParam (K.weight x q.2)).1 (joinParam (K.weight x q.2)).2 (K.radius x q) =
        K.riseTerm A x q := fun q hq => by
    simp [riseTerm, hq.1, hx, lateUp]
  have h₁ : 1 ≤ K.radius x q₀ := ge_of_tendsto hσ (hmem.mono fun q hq => (hcond q hq).1.le)
  rcases h₁.lt_or_eq with h | h
  · obtain ⟨h2, hk⟩ : K.radius x q₀ = 2 ∧ (joinParam (K.weight x q₀.2)).2 = 0 := by
      have : ¬ (K.radius x q₀ ≠ 2 ∨ 0 < (joinParam (K.weight x q₀.2)).2) := fun h' =>
        hn (by simpa [mainCond, hx] using And.intro h h')
      rw [not_or, not_not, not_lt] at this
      exact ⟨this.1, le_antisymm this.2 (clamp_mem _).1⟩
    refine (tendsto_abs_atBot_atTop.comp ((hflat.mul hg).add_atBot (tendsto_join_two hc
      (hk ▸ ((continuous_snd.tendsto _).comp hp)) (h2 ▸ hσ) (hmem.mono fun q hq => ?_)))).congr'
      (hmem.mono fun q hq => congrArg abs (heq q hq))
    rcases (hcond q hq).2 with h | h
    · exact add_pos_of_nonneg_of_pos (clamp_mem _).1 (sq_pos_of_ne_zero (sub_ne_zero.2 h))
    · exact add_pos_of_pos_of_nonneg h (sq_nonneg _)
  · refine (tendsto_abs_atTop_atTop.comp ((hflat.mul hg).add_atTop (tendsto_join_one hc
      (Eventually.of_forall fun q => (clamp_mem _).1)
      (tendsto_nhdsWithin_iff.2 ⟨h.symm ▸ hσ, hmem.mono fun q hq => (hcond q hq).1⟩)))).congr'
      (hmem.mono fun q hq => congrArg abs (heq q hq))

omit [Fintype ι] in
/-- The rise of the main sheet escapes at the ends of its domain. -/
theorem tendsto_main_end (x : ι) {q₀ : EuclideanSpace ℝ (Fin (r + 1)) × P}
    (hq₀ : q₀ ∈ K.core x) (hn : ¬ K.mainCond A x (K.radius x q₀) q₀.2)
    (hne : (𝓝[{q ∈ K.dom x | K.mainCond A x (K.radius x q) q.2}] q₀).NeBot) :
    Tendsto (fun q => |K.riseTerm A x q|)
      (𝓝[{q ∈ K.dom x | K.mainCond A x (K.radius x q) q.2}] q₀) atTop := by
  by_cases hx : x ∈ A
  · exact tendsto_main_end_of_mem x hq₀ hn hx hne
  · exact tendsto_main_end_of_notMem x hq₀ hn hx hne

/-- Near a point of a disc the main sheet is defined on it as on the disc and only that disc
counts. -/
theorem eventually_mainCond (hA : K.IsStaged A) {q₀ : EuclideanSpace ℝ (Fin (r + 1)) × P}
    (hq₀ : q₀ ∈ familyGraph v) (hxc : q₀ ∈ K.core x) :
    ∀ᶠ q in 𝓝[familyGraph v ∩ K.domain A none] q₀,
      q ∈ {q ∈ K.dom x | K.mainCond A x (K.radius x q) q.2} ∧
        ∑ y, K.riseTerm A y q = K.riseTerm A x q := by
  filter_upwards [eventually_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (eventually_core_only hq₀ hxc)] with q hq hq'
  refine ⟨⟨hq'.1, ?_⟩, Finset.sum_eq_single x
    (fun y _ hy => riseTerm_eq_zero hA (hq'.2 y hy)) fun h => absurd (Finset.mem_univ x) h⟩
  by_cases hc : q ∈ K.core x
  · exact hq.2 x hc
  · have hσ : q.2 ∉ K.valid x ∨ 4 < K.radius x q :=
      (em (q.2 ∈ K.valid x)).symm.imp id fun hv => not_le.1 fun h => hc ⟨hq'.1, hv, h⟩
    have h0 := K.radius_nonneg x q hq'.1
    unfold mainCond
    split_ifs with hx
    · rcases hσ with hv | h4
      · rw [K.weight_eq_zero x _ hv, dipParam_zero]
        dsimp only
        linarith
      · linarith [dipParam_radius_le (K.weight x q.2)]
    · rcases hσ with hv | h4
      · exact absurd (hA.valid hx q.2) hv
      · exact ⟨by linarith, Or.inl (by linarith)⟩

/-- The sheets of a stage form a family of disjoint escaping sheets. -/
theorem isSheets (hA : K.IsStaged A) (hfix : ∀ s, ∀ e ∈ carrier (v s), X.proj e = e) :
    IsSheets v X.proj (K.sheet X A) (K.domain A) where
  map_eq_self := hfix
  isOpen := isOpen_domain
  isSmooth := isSmooth_sheet X hA
  map_eq_zero i q _ := by
    cases i <;> exact X.proj_move _ _
  escape i q₀ hq₀ hn := by
    rcases eq_or_neBot (𝓝[familyGraph v ∩ K.domain A i] q₀) with hbot | hne
    · rw [hbot]
      exact tendsto_bot
    cases i with
    | none =>
      obtain ⟨x, hxc, hfail⟩ : ∃ x, q₀ ∈ K.core x ∧ ¬ K.mainCond A x (K.radius x q₀) q₀.2 := by
        simpa [domain] using hn
      have hev := eventually_mainCond hA hq₀ hxc
      have hto : Tendsto id (𝓝[familyGraph v ∩ K.domain A none] q₀)
          (𝓝[{q ∈ K.dom x | K.mainCond A x (K.radius x q) q.2}] q₀) :=
        tendsto_nhdsWithin_iff.2 ⟨nhdsWithin_le_nhds, hev.mono fun q hq => hq.1⟩
      have hne' := hto.neBot
      refine tendsto_atTop_mono' _ ?_ ((tendsto_main_end x hxc hfail hne').comp hto)
      refine hev.mono fun q hq => le_trans (le_of_eq ?_) (X.abs_le_norm_move _ _)
      exact congrArg abs hq.2.symm
    | some x =>
      have hc : q₀ ∈ K.core x := (K.isClosed_core x).closure_subset
        (closure_mono (fun q hq => core_of_troughCond hA hq.2.1 hq.2.2)
          (mem_closure_iff_nhdsWithin_neBot.2 hne))
      have hto : Tendsto id (𝓝[familyGraph v ∩ K.domain A (some x)] q₀)
          (𝓝[K.domain A (some x)] q₀) := nhdsWithin_mono _ inter_subset_right
      exact tendsto_atTop_mono (fun q => X.abs_le_norm_move _ _)
        ((tendsto_trough_end x hc hn hto.neBot).comp hto)
  disjoint := sheet_disjoint X hA

end DiscFamily

end StableMappingClass.PositiveBoundary
