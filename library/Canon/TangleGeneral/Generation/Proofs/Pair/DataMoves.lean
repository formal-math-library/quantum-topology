import Canon.TangleGeneral.Generation.Proofs.Pair.Contract
import Canon.TangleGeneral.Generation.Proofs.Pair.DataDeform

/-!
# Operations on the data of pairs

The marks and the heights of the data of a pair can be replaced, keeping the turns,
and their horizontal parts contracted to straight lines over a smooth map of parameters; the marks
are then the horizontal velocities.

## Main definitions

* `TangleGeneral.Generation.PairData.withMark`, `PairData.withHeight`: replacing marks, heights.
* `TangleGeneral.Generation.PairData.contract`: contracting the horizontal part.

## Main results

* `TangleGeneral.Generation.PairArc.dir_contract`: the horizontal velocity of a contracted arc.
-/

open Set Filter HigherBord HigherTangle
open scoped ContDiff Topology Matrix

noncomputable section

namespace TangleGeneral.Generation

variable {k l m : ℕ} {kk : Fin (k + 1) → ℕ} {c : ∀ i, Fin (kk i)}

namespace PairArc

variable (A : PairArc k l) (g : ℝ × (Fin (l + 1) → ℝ) → ℝ) (hg : ContDiffOn ℝ ∞ g A.domain)

/-- The arc with the same horizontal part and another height. -/
def withHeight : PairArc k l where
  domain := A.domain
  path q := Fin.snoc (α := fun _ ↦ ℝ) (A.horizontal q) (g q)
  isOpen_domain := A.isOpen_domain
  zero_mem := A.zero_mem
  ordConnected := A.ordConnected
  bounded := A.bounded
  smooth := contDiffOn_pi.2 fun i ↦ by
    cases i using Fin.lastCases with
    | last => simpa using hg
    | cast i => simpa [horizontal] using contDiffOn_pi.1 A.smooth i.castSucc
  speed s v hv := by simpa [horizontal] using A.speed s v hv
  forward s := by simpa [horizontal] using A.forward s

/-- Replacing the height keeps the horizontal velocity. -/
@[simp]
theorem dir_withHeight {s : ExtSimplex l} {v : ℝ} (hv : v ∈ A.times s) :
    (A.withHeight g hg).dir s v = A.dir s v :=
  funext fun i ↦ ((A.withHeight g hg).hasDerivAt_path (s := s) hv i.castSucc).unique
    ((A.hasDerivAt_path hv i.castSucc).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by simp [withHeight, horizontal]))

/-- The height of the arc with another height. -/
@[simp]
theorem height_withHeight (s : ExtSimplex l) :
    (A.withHeight g hg).height s = fun v ↦ g (v, s.1) :=
  funext fun v ↦ by simp [height, withHeight]

/-- The horizontal velocity is continuous in the time and the parameter. -/
theorem continuousOn_dir :
    ContinuousOn (fun p : ℝ × ExtSimplex l ↦ A.dir p.2 p.1) {p | p.1 ∈ A.times p.2} :=
  continuousOn_pi.2 fun i ↦ continuousOn_pi.1 A.continuousOn_velocity i.castSucc

/-- A horizontal vector pairs with the velocity as with the horizontal velocity. -/
theorem snoc_zero_dotProduct_velocity (s : ExtSimplex l) (v : ℝ) (u : Fin k → ℝ) :
    (Fin.snoc (α := fun _ ↦ ℝ) u 0) ⬝ᵥ A.velocity s v = u ⬝ᵥ A.dir s v := by
  simp [dotProduct, Fin.sum_univ_castSucc, dir]

/-- At every scale the horizontal velocity of a contracted arc is the stretched one at the scaled
time. -/
theorem dir_contract (p : Shrinking l m) {s : ExtSimplex m} {v : ℝ}
    (hv : v ∈ A.times (p.map s)) :
    (A.contract p).dir s v = p.stretch s.1 • A.dir (p.map s) (p.scale s.1 * v) :=
  funext fun i ↦ A.velocity_contract_castSucc p hv i

end PairArc

namespace Shrinking

variable (p : Shrinking l m)

/-- Intervals pulled back along the map of parameters. -/
def pullInt {n : ℕ} (I : IntSimplex n l) : IntSimplex n m where
  a j s := I.a j (p.map s)
  b j s := I.b j (p.map s)
  smooth_a j := by
    obtain ⟨G, hG, e⟩ := I.smooth_a j
    exact ⟨G ∘ p.param, hG.comp p.smooth_param, fun s ↦ e (p.map s)⟩
  smooth_b j := by
    obtain ⟨G, hG, e⟩ := I.smooth_b j
    exact ⟨G ∘ p.param, hG.comp p.smooth_param, fun s ↦ e (p.map s)⟩
  lt j s := I.lt j (p.map s)
  a_mono i j h s := I.a_mono i j h (p.map s)
  b_mono i j h s := I.b_mono i j h (p.map s)

end Shrinking

namespace PairData

variable (D : PairData kk c l)

/-- The data with other marks. -/
def withMark (μ : ℝ × ExtSimplex l → Fin (k + 1) → ℝ)
    (hμ : ContinuousOn μ {p | p.1 ∈ D.arc.times p.2})
    (hpos : ∀ (s : ExtSimplex l), ∀ v ∈ D.arc.times s, 0 < μ (v, s) ⬝ᵥ D.arc.velocity s v) :
    PairData kk c l :=
  { D with mark := μ, continuousOn_mark := hμ, mark_pos := hpos }

/-- The horizontal velocities as marks. -/
def dirMark (p : ℝ × ExtSimplex l) : Fin (k + 1) → ℝ :=
  Fin.snoc (α := fun _ ↦ ℝ) (D.arc.dir p.2 p.1) 0

/-- They are continuous. -/
theorem continuousOn_dirMark : ContinuousOn D.dirMark {p | p.1 ∈ D.arc.times p.2} :=
  continuousOn_pi.2 fun i ↦ by
    cases i using Fin.lastCases with
    | last => simpa [dirMark] using continuousOn_const
    | cast i => simpa [dirMark] using continuousOn_pi.1 D.arc.continuousOn_dir i

/-- Positive marks form a convex set. -/
theorem mark_pos_convexCombination {μ ν : Fin (k + 1) → ℝ} {s : ExtSimplex l} {v a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hμ : 0 < μ ⬝ᵥ D.arc.velocity s v)
    (hν : 0 < ν ⬝ᵥ D.arc.velocity s v) :
    0 < ((1 - a) • μ + a • ν) ⬝ᵥ D.arc.velocity s v := by
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  exact convex_Ioi (0 : ℝ) hμ hν (sub_nonneg.2 ha.2) ha.1 (sub_add_cancel _ _)

/-- **The data with another height**, marked by the horizontal velocities. -/
def withHeight (g : ℝ × (Fin (l + 1) → ℝ) → ℝ) (hg : ContDiffOn ℝ ∞ g D.arc.domain)
    (hprofile : ∀ s : ExtSimplex l, IsPairProfile (D.arc.times s) ((D.I (Fin.last k)).a 0 s)
      ((D.I (Fin.last k)).b (c (Fin.last k)).castSucc s)
      ((D.I (Fin.last k)).a (c (Fin.last k)).succ s)
      ((D.I (Fin.last k)).b (Fin.last (kk (Fin.last k))) s) fun v ↦ g (v, s.1)) :
    PairData kk c l where
  I := D.I
  arc := D.arc.withHeight g hg
  cell s v hv i := by simpa [PairArc.withHeight, PairArc.horizontal] using D.cell s v hv i
  profile s := by
    rw [PairArc.height_withHeight]
    exact hprofile s
  unit s := by
    rw [D.arc.dir_withHeight g hg (D.arc.zero_mem s)]
    exact D.unit s
  up := D.up
  turn := D.turn
  continuousOn_turn := D.continuousOn_turn
  turn_ne_zero := D.turn_ne_zero
  turn_zero s v hv := by
    rw [D.arc.dir_withHeight g hg (s := s) (v := v) hv]
    exact D.turn_zero s v hv
  turn_one := D.turn_one
  mark := D.dirMark
  continuousOn_mark := D.continuousOn_dirMark
  mark_pos s v hv := by
    rw [dirMark, PairArc.snoc_zero_dotProduct_velocity,
      D.arc.dir_withHeight g hg (s := s) (v := v) hv, D.dir_unit hv]
    exact one_pos

variable (p : Shrinking l m) (hp : ∀ s : ExtSimplex m, p.stretch s.1 = 1)
  (hcell : ∀ (s : ExtSimplex m), ∀ v ∈ D.arc.times (p.map s), ∀ i : Fin k,
    (D.arc.contract p).path (v, s.1) i.castSucc ∈
      Ioo ((D.I i.castSucc).b (c i.castSucc).castSucc (p.map s))
        ((D.I i.castSucc).a (c i.castSucc).succ (p.map s)))

/-- **The contracted data**: the horizontal part is contracted by the scale, the turn at a time is
that at the scaled time, and the marks are the horizontal velocities. -/
def contract : PairData kk c m where
  I i := p.pullInt (D.I i)
  arc := D.arc.contract p
  cell s v hv i := hcell s v (D.arc.times_contract p s ▸ hv) i
  profile s := by
    rw [D.arc.times_contract p s, D.arc.height_contract p s]
    exact D.profile (p.map s)
  unit s := by
    rw [D.arc.dir_contract p (D.arc.zero_mem _), hp, one_smul, mul_zero]
    exact D.unit (p.map s)
  up := D.up
  turn q := D.turn (p.scale q.2.1.1 * q.1, p.map q.2.1, q.2.2)
  continuousOn_turn := by
    refine D.continuousOn_turn.comp
      ((((p.smooth_scale.continuous.comp (continuous_subtype_val.comp
        (continuous_fst.comp continuous_snd))).mul continuous_fst).prodMk
          ((p.continuous_map.comp (continuous_fst.comp continuous_snd)).prodMk
            (continuous_snd.comp continuous_snd)))).continuousOn fun q hq ↦ ?_
    exact D.arc.scale_mul_mem p (D.arc.times_contract p q.2.1 ▸ hq)
  turn_ne_zero q hq :=
    D.turn_ne_zero _ (D.arc.scale_mul_mem p (D.arc.times_contract p q.2.1 ▸ hq))
  turn_zero s v hv := by
    have hv' : v ∈ D.arc.times (p.map s) := D.arc.times_contract p s ▸ hv
    rw [D.arc.dir_contract p hv', hp, one_smul]
    exact D.turn_zero _ _ (D.arc.scale_mul_mem p hv')
  turn_one s v hv :=
    D.turn_one _ _ (D.arc.scale_mul_mem p (D.arc.times_contract p s ▸ hv))
  mark q := Fin.snoc (α := fun _ ↦ ℝ) ((D.arc.contract p).dir q.2 q.1) 0
  continuousOn_mark := continuousOn_pi.2 fun i ↦ by
    cases i using Fin.lastCases with
    | last => simpa using continuousOn_const
    | cast i => simpa using continuousOn_pi.1 (D.arc.contract p).continuousOn_dir i
  mark_pos s v hv := by
    have hv' : v ∈ D.arc.times (p.map s) := D.arc.times_contract p s ▸ hv
    rw [PairArc.snoc_zero_dotProduct_velocity, D.arc.dir_contract p hv', hp, one_smul,
      D.dir_unit (D.arc.scale_mul_mem p hv')]
    exact one_pos

end PairData

end TangleGeneral.Generation
