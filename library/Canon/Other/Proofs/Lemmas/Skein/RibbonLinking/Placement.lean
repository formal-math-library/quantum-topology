import Canon.Other.Proofs.Lemmas.Knot.Chain.Linking
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Replace
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.SweepCurve
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# The flow of a ribbon graph as a cycle

A degree on colours turns a closed ribbon graph in space into a chain: its cores, each with the
degree of its colour, and in each coupon segments from the middle to the places. The ends of these
curves are nodes, which are the circles, the middles and the places. A graph whose coupons take in
as much degree as they give out has a cycle for its chain.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein.RibbonLinking

open ChainLinking RibbonTangle GaussIntegral

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- Some vector completes two independent vectors to a positive triple. -/
lemma exists_triple_pos {a b : V} (h : LinearIndependent ℝ ![a, b]) :
    ∃ c, 0 < triple a b c := by
  refine ⟨!₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0], ?_⟩
  rw [LinearIndependent.pair_iff] at h
  set u := a 1 * b 2 - a 2 * b 1 with hu
  set v := a 2 * b 0 - a 0 * b 2 with hv
  set w := a 0 * b 1 - a 1 * b 0 with hw
  have e : triple a b !₂[u, v, w] = u ^ 2 + v ^ 2 + w ^ 2 := by
    simp [triple_def, hu, hv, hw]; ring
  rw [e]
  refine lt_of_le_of_ne (by positivity) fun h0 => ?_
  obtain ⟨hu0, hv0, hw0⟩ : u = 0 ∧ v = 0 ∧ w = 0 := ⟨by nlinarith, by nlinarith, by nlinarith⟩
  have hb : ∀ i, b i • a - a i • b = 0 := fun i => by
    ext j
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  have ha : ∀ i, a i = 0 := fun i => by
    simpa using (h (b i) (-a i) (by rw [neg_smul, ← sub_eq_add_neg]; exact hb i)).2
  exact one_ne_zero (h 1 0 (by ext i; simp [ha i])).1

variable (T : Tangle κ Coupon)

/-- The curves of the chain: the strands and the segments to the places of the coupons. -/
abbrev FlowPiece : Type := T.Strand ⊕ Σ c, (T.label c).Port

/-- The ends of these curves: circles, middles of coupons and places. -/
abbrev FlowNode : Type := Fin T.numLoops ⊕ Fin T.numCoupons ⊕ Σ c, (T.label c).Port

/-- The degree that flows out of a coupon at a place. -/
def outWeight (deg : κ → ℤ) (l : CouponLabel κ Coupon) (p : l.Port) : ℤ :=
  bif l.arrives p then -deg (l.portEnd p).1 else deg (l.portEnd p).1

/-- The multiplicity of a curve of the chain. -/
def flowWeight (deg : κ → ℤ) : FlowPiece T → ℤ :=
  Sum.elim (fun e => deg (T.strandColour e)) fun x => outWeight deg (T.label x.1) x.2

/-- Each coupon takes in as much degree as it gives out. -/
def IsBalanced (deg : κ → ℤ) : Prop := ∀ c, ∑ p, outWeight deg (T.label c) p = 0

/-- The middle of the unit square. -/
def middlePoint : ℝ × ℝ := (1 / 2, 1 / 2)

/-- The parameter in the square of a segment to a place. -/
def spoke (q : ℝ × ℝ) (s : ℝ) : ℝ × ℝ := middlePoint + s • (q - middlePoint)

/-- Cores, framings and squares in space for the indices of a graph. -/
structure Placement where
  /-- The cores. -/
  core : T.Strand → ℝ → V
  /-- The framings. -/
  frame : T.Strand → ℝ → V
  /-- The squares. -/
  square : Fin T.numCoupons → ℝ × ℝ → V

/-- The placement of the graph itself. -/
def ownPlacement : Placement T := ⟨T.curve, framing T, T.coupon⟩

variable {T}

namespace Placement

variable (Q : Placement T)

/-- The velocity of a core. -/
def coreVelocity (e : T.Strand) (t : ℝ) : V := derivWithin (Q.core e) (Icc 0 1) t

/-- The derivative of a square. -/
def squareDeriv (c : Fin T.numCoupons) (q : ℝ × ℝ) : ℝ × ℝ →L[ℝ] V :=
  fderivWithin ℝ (Q.square c) (Icc (0 : ℝ × ℝ) 1) q

/-- A curve of the chain, on the unit interval. -/
def curve : FlowPiece T → ℝ → V :=
  Sum.elim Q.core fun x s => Q.square x.1 (spoke ((T.label x.1).portPoint x.2) s)

/-- Its velocity. -/
def velocity : FlowPiece T → ℝ → V :=
  Sum.elim Q.coreVelocity fun x s =>
    Q.squareDeriv x.1 (spoke ((T.label x.1).portPoint x.2) s)
      ((T.label x.1).portPoint x.2 - middlePoint)

/-- The position of a node. -/
def position : FlowNode T → V :=
  Sum.elim (fun i => Q.core (.inl i) 0) <| Sum.elim (fun c => Q.square c middlePoint)
    fun x => Q.square x.1 ((T.label x.1).portPoint x.2)

/-- The placed pieces are embedded like those of a graph. -/
structure IsEmbedded : Prop where
  smooth_core : ∀ e, ContDiffOn ℝ 1 (Q.core e) (Icc 0 1)
  smooth_square : ∀ c, ContDiffOn ℝ 1 (Q.square c) (Icc (0 : ℝ × ℝ) 1)
  independent : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![Q.coreVelocity e t, Q.frame e t]
  periodic : ∀ i, Q.core (.inl i) 1 = Q.core (.inl i) 0 ∧
    Q.coreVelocity (.inl i) 1 = Q.coreVelocity (.inl i) 0 ∧ Q.frame (.inl i) 1 = Q.frame (.inl i) 0
  injective_squareDeriv : ∀ c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, Injective (Q.squareDeriv c q)
  injOn_square : InjOn (fun x : Fin T.numCoupons × (ℝ × ℝ) => Q.square x.1 x.2)
    {x | x.2 ∈ Icc (0 : ℝ × ℝ) 1}
  core_eq : ∀ e e', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, Q.core e t = Q.core e' t' →
    e = e' ∧ (t = t' ∨ ∃ i, e = .inl i ∧ ((t = 0 ∧ t' = 1) ∨ (t = 1 ∧ t' = 0)))
  core_eq_square : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1,
    Q.core e t = Q.square c q → ∃ j, e = .inr j ∧ (t = 0 ∨ t = 1)

/-- The end `b` of the arc `i` lies at the place `x` as in a graph. -/
structure IsAt (i : Fin T.numEdges) (b : Fin 2) (x : Σ c, (T.label c).Port) : Prop where
  colour : T.edgeColour i = ((T.label x.1).portEnd x.2).1
  arrives : decide (b = 1) = (T.label x.1).arrives x.2
  position : Q.core (.inr i) ((b : ℕ) : ℝ) = Q.square x.1 ((T.label x.1).portPoint x.2)
  directions : ∃ a e : ℝ, 0 < (if ((T.label x.1).portEnd x.2).2 then a else -a) ∧ a * e < 0 ∧
    Q.coreVelocity (.inr i) ((b : ℕ) : ℝ) =
      a • Q.squareDeriv x.1 ((T.label x.1).portPoint x.2) (0, 1) ∧
    Q.frame (.inr i) ((b : ℕ) : ℝ) =
      e • Q.squareDeriv x.1 ((T.label x.1).portPoint x.2) (1, 0)

/-- The arcs are attached as in the graph. -/
def IsAttached : Prop :=
  ∀ i b x, T.endpoint (i, b) = Sum.inl x → Q.IsAt i b x

/-- At the ribbons and squares a vector field points to their positive side. -/
structure IsPositiveField (N : V → V) : Prop where
  core : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, 0 < triple (Q.coreVelocity e t) (Q.frame e t) (N (Q.core e t))
  square : ∀ c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1,
    0 < triple (Q.squareDeriv c q (1, 0)) (Q.squareDeriv c q (0, 1)) (N (Q.square c q))

end Placement

variable (deg : κ → ℤ)

/-- The place at which an end of an arc of a closed graph lies. -/
def portAt (hT : T.numEnds = 0) (i : Fin T.numEdges) (b : Fin 2) : Σ c, (T.label c).Port :=
  (T.endpoint (i, b)).elim id fun k => (hT ▸ k).elim0

/-- The node at an end of a curve of the chain of a closed graph. -/
def flowEnd (hT : T.numEnds = 0) : FlowPiece T → Fin 2 → FlowNode T
  | .inl (.inl i), _ => .inl i
  | .inl (.inr i), b => .inr (.inr (portAt hT i b))
  | .inr x, b => if b = 0 then .inr (.inl x.1) else .inr (.inr x)

lemma endpoint_eq (hT : T.numEnds = 0) (i : Fin T.numEdges) (b : Fin 2) :
    T.endpoint (i, b) = Sum.inl (portAt hT i b) := by
  rcases h : T.endpoint (i, b) with x | k
  · simp [portAt, h]
  · exact (hT ▸ k).elim0

lemma spoke_mem (p : ℝ × ℝ) (hp : p ∈ Icc (0 : ℝ × ℝ) 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    spoke p s ∈ Icc (0 : ℝ × ℝ) 1 := by
  obtain ⟨⟨a, b⟩, c, d⟩ := hp
  obtain ⟨s0, s1⟩ := hs
  simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at a b c d
  simp only [spoke, middlePoint, mem_Icc, Prod.le_def, Prod.fst_zero, Prod.snd_zero, Prod.fst_one,
    Prod.snd_one, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, smul_eq_mul]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

lemma portPoint_mem (l : CouponLabel κ Coupon) (p : l.Port) :
    l.portPoint p ∈ Icc (0 : ℝ × ℝ) 1 := by
  have h : ∀ {n : ℕ} (j : Fin n), ((j : ℕ) + 1 : ℝ) / (n + 1) ∈ Icc (0 : ℝ) 1 := fun {n} j =>
    ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast Nat.succ_le_succ j.2.le)⟩
  rcases p with j | j <;>
    exact ⟨⟨(h j).1, by simp [CouponLabel.portPoint]⟩, (h j).2, by simp [CouponLabel.portPoint]⟩

/-- Segments to two places that meet away from the middle go to one place. -/
lemma spoke_dir_inj (l : CouponLabel κ Coupon) {p p' : l.Port} {a a' : ℝ} (ha : 0 ≤ a)
    (ha' : 0 ≤ a') (h : a • (l.portPoint p - middlePoint) = a' • (l.portPoint p' - middlePoint)) :
    (a = 0 ∧ a' = 0) ∨ (p = p' ∧ a = a') := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] at h1 h2
  rcases p with j | j <;> rcases p' with j' | j' <;>
    simp only [CouponLabel.portPoint, Sum.elim_inl, Sum.elim_inr, middlePoint] at h1 h2
  case inl.inr => left; constructor <;> linarith
  case inr.inl => left; constructor <;> linarith
  all_goals
    obtain rfl : a = a' := by linarith
    rcases ha.eq_or_lt with ha0 | ha0
    · exact .inl ⟨ha0.symm, ha0.symm⟩
    have h3 := sub_left_injective (mul_left_cancel₀ ha0.ne' h1)
    rw [div_left_inj' (by positivity), add_left_inj, Nat.cast_inj] at h3
    exact .inr ⟨by rw [Fin.ext h3], rfl⟩

/-- The combinatorial boundary of the chain of a balanced graph is zero. -/
theorem sum_flowWeight_smul (hT : T.numEnds = 0) (hbal : IsBalanced T deg) :
    ∑ x, flowWeight T deg x • (Finsupp.single (flowEnd hT x 1) (1 : ℤ) -
      Finsupp.single (flowEnd hT x 0) 1) = 0 := by
  classical
  set f : Fin T.numEdges × Fin 2 → (Σ c, (T.label c).Port) := fun y => portAt hT y.1 y.2
  have hf' : ∀ y, T.endpoint y = Sum.inl (f y) := fun y => endpoint_eq hT y.1 y.2
  have hf : Bijective f :=
    ⟨fun y y' e => T.endpoint.injective (by rw [hf', hf', e]), fun x =>
      ⟨T.endpoint.symm (.inl x), Sum.inl_injective (β := Fin T.numEnds) (by
        rw [← hf', Equiv.apply_symm_apply])⟩⟩
  set g : (Σ c, (T.label c).Port) → FlowNode T →₀ ℤ :=
    fun x => outWeight deg (T.label x.1) x.2 • Finsupp.single (Sum.inr (Sum.inr x)) 1
  have hw : ∀ i b, outWeight deg (T.label (portAt hT i b).1) (portAt hT i b).2 =
      if b = 1 then -deg (T.edgeColour i) else deg (T.edgeColour i) := fun i b => by
    obtain ⟨hc, harr, -⟩ :=
      T.attached i b (portAt hT i b).1 (portAt hT i b).2 (endpoint_eq hT i b)
    rw [outWeight, ← harr, ← hc]
    fin_cases b <;> simp
  have hedge : ∀ i, flowWeight T deg (.inl (.inr i)) •
      (Finsupp.single (flowEnd hT (.inl (.inr i)) 1) (1 : ℤ) -
        Finsupp.single (flowEnd hT (.inl (.inr i)) 0) 1) = -g (f (i, 1)) - g (f (i, 0)) := fun i =>
            by
    simp [g, f, hw, flowWeight, flowEnd, EmbeddedRibbonGraph.strandColour, smul_sub]
  have h1 : ∑ i, (g (f (i, 0)) + g (f (i, 1))) = ∑ x, g x := by
    rw [← hf.sum_comp g, Fintype.sum_prod_type]
    simp [Fin.sum_univ_two]
  have h2 : ∑ x : Σ c, (T.label c).Port, flowWeight T deg (.inr x) •
      Finsupp.single (Sum.inr (Sum.inl x.1) : FlowNode T) (1 : ℤ) = 0 := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_eq_zero fun c _ => ?_
    simp only [flowWeight, Sum.elim_inr, ← Finset.sum_smul, hbal c, zero_smul]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [hedge]
  simp only [flowEnd, sub_self, smul_zero, Finset.sum_const_zero, zero_add, one_ne_zero, if_false,
    if_true, smul_sub, Finset.sum_sub_distrib, h2, sub_zero]
  rw [show (∑ x : Σ c, (T.label c).Port, flowWeight T deg (.inr x) •
    Finsupp.single (Sum.inr (Sum.inr x) : FlowNode T) (1 : ℤ)) = ∑ x, g x from rfl, ← h1]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  abel

end Canon.Skein.RibbonLinking
