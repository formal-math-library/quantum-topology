import Canon.Topology.Knot.Polynomial.Existence.ReadOff
import Canon.Topology.Knot.Polynomial.Existence.Disc
import Canon.Topology.Knot.Polynomial.Existence.SkeinCore
import Canon.Topology.Knot.Polynomial.Existence.SkeinMatch
import Canon.Topology.Knot.Polynomial.Existence.SkeinLocal
import Canon.Topology.Knot.Polynomial.Existence.SkeinEnds
import Mathlib.Combinatorics.Enumerative.DoubleCounting

open Set

namespace Khovanov.PlaneDiagram.sc

open Code
open _root_.Khovanov.PlaneDiagram.a5s
open SkeinGeo

variable {D : PlaneDiagram} {D' : PlaneDiagram}
variable {K : Set (ℝ × ℝ)}

/-- No parameter strictly between `a` and `b` puts component `l` on a crossing. -/
def Gap (E : PlaneDiagram) (l : Fin E.n) (a b : ℝ) : Prop :=
  ∀ z, a < z → z < b → (E.toFun l z).1 ∉ E.crossings

lemma toFun_add_int (l : Fin D.n) (x : ℝ) (n : ℤ) :
    D.toFun l (x + n) = D.toFun l x := by
  have hturns := (D.periodic l).int_mul n x
  simpa using hturns

lemma Gap.mono {l : Fin D.n} {a b a' b' : ℝ} (G : Gap D l a b)
    (ha : a ≤ a') (hb : b' ≤ b) : Gap D l a' b' := by
  intro z h₁ h₂
  exact G z (lt_of_le_of_lt ha h₁) (lt_of_lt_of_le h₂ hb)

lemma Gap.trans {l : Fin D.n} {a b d : ℝ} (G : Gap D l a b) (G' : Gap D l b d)
    (hb : (D.toFun l b).1 ∉ D.crossings) : Gap D l a d := by
  intro z haz hzd
  rcases lt_trichotomy z b with hz | hz | hz
  · exact G z haz hz
  · rw [hz]
    exact hb
  · exact G' z hz hzd

lemma Gap.add_int {l : Fin D.n} {a b : ℝ} (G : Gap D l a b) (n : ℤ) :
    Gap D l (a + n) (b + n) := by
  intro z h₁ h₂
  have key := G (z - n) (by linarith) (by linarith)
  rwa [← toFun_add_int l (z - n) n, sub_add_cancel] at key

lemma toFun_fract_eq {l : Fin D.n} {x : ℝ} {r : Pass D}
    (hl : r.comp = l) (hx : Int.fract x = r.t) : D.toFun l x = r.pt := by
  subst hl
  rw [← Pass.toFun_fract, hx]
  rfl

/-- The pass after `r` is `r'` exactly when some crossing-free stretch leads from `r` to `r'`. -/
theorem eq_succ_iff' {r r' : Pass D} :
    r' = succ D r ↔
      r'.comp = r.comp ∧
        ∃ a b : ℝ, Int.fract a = r.t ∧ Int.fract b = r'.t ∧ a < b ∧ Gap D r.comp a b := by
  rw [eq_succ_iff]
  constructor
  · rintro ⟨hc, a, b, ha, hb, hab, -, hfree⟩
    exact ⟨hc, a, b, ha, hb, hab,
      fun z h₁ h₂ hz => hfree (Pass.mk' r.comp z hz) rfl z rfl ⟨h₁, h₂⟩⟩
  · rintro ⟨hc, a, b, ha, hb, hab, G⟩
    -- a full turn brings us back to `r`, so the stretch is at most that long
    have hturn : b ≤ a + 1 := by
      refine not_lt.1 fun hcon => G (a + 1) (by linarith) hcon ?_
      have hback : D.toFun r.comp (a + 1) = r.pt := by
        have hone := toFun_add_int r.comp a 1
        rw [Int.cast_one] at hone
        exact hone.trans (toFun_fract_eq (r := r) rfl ha)
      rw [hback]
      exact r.2.2
    refine ⟨hc, a, b, ha, hb, hab, hturn, fun q hq z hz hmem => G z hmem.1 hmem.2 ?_⟩
    rw [toFun_fract_eq hq hz]
    exact q.2.2

/-- A crossing-free stretch of `D` outside `int K` has a counterpart in `D'`, which is free of
crossings as well. -/
lemma transport (hEq : D'.orientedOutside K = D.orientedOutside K)
    {l : Fin D.n} {l' : Fin D'.n} {a b c : ℝ} (hab : a ≤ b)
    (hstart : D'.toFun l' c = D.toFun l a)
    (hfar : ∀ x ∈ Icc a b, (D.toFun l x).1 ∉ interior K) (G : Gap D l a b) :
    ∃ d, c ≤ d ∧ (a < b → c < d) ∧
      D'.toFun l' d = D.toFun l b ∧ Gap D' l' c d := by
  obtain ⟨d, φ, hφa, hφb, -, hφ, hrange, hφv⟩ := matching hEq hab hstart hfar
  have ma : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have mb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hlt : a < b → c < d := by
    intro hab'
    calc
      c = φ a := hφa.symm
      _ < φ b := hφ ma mb hab'
      _ = d := hφb
  have hle : c ≤ d := by
    rcases eq_or_lt_of_le hab with e | hab'
    · have hcd : c = d := hφa.symm.trans ((congrArg φ e).trans hφb)
      exact hcd.le
    · exact (hlt hab').le
  refine ⟨d, hle, hlt, (congrArg (D'.toFun l') hφb.symm).trans (hφv b mb), ?_⟩
  intro z hz₁ hz₂ hz
  have hzr : z ∈ Icc c d := ⟨hz₁.le, hz₂.le⟩
  rw [← hrange] at hzr
  obtain ⟨y, hy, rfl⟩ := hzr
  have hay : a < y :=
    lt_of_le_of_ne hy.1 fun e => hz₁.ne (hφa.symm.trans (congrArg φ e))
  have hyb : y < b :=
    lt_of_le_of_ne hy.2 fun e => hz₂.ne ((congrArg φ e).trans hφb)
  rw [hφv y hy] at hz
  exact G y hay hyb (mem_crossings_of_off hEq (hfar y hy) hz)

/-- At time `x`, a traveller on component `l` is at the pass `q`. -/
def Pos (q : Pass D) (l : Fin D.n) (x : ℝ) : Prop :=
  q.comp = l ∧ Int.fract x = q.t

lemma pos_of_pt {q : Pass D} {l : Fin D.n} {x : ℝ}
    (hq : q.pt = D.toFun l x) : Pos q l x := by
  rcases D.eq _ _ _ _ hq with ⟨hl, n, hn⟩
  refine ⟨hl, ?_⟩
  rw [hn, Int.fract_add_intCast]
  exact fract_t _

lemma pt_of_pos {q : Pass D} {l : Fin D.n} {x : ℝ} (hq : Pos q l x) :
    D.toFun l x = q.pt :=
  toFun_fract_eq hq.1 hq.2

lemma pos_add_int {q : Pass D} {l : Fin D.n} {x : ℝ} (hq : Pos q l x) (n : ℤ) :
    Pos q l (x + n) := by
  refine ⟨hq.1, ?_⟩
  rw [Int.fract_add_intCast, hq.2]

/-- If no crossing separates two passes located on the same component, they are consecutive. -/
lemma succ_of_pos {r r' : Pass D} {l : Fin D.n} {a b : ℝ}
    (hr : Pos r l a) (hr' : Pos r' l b) (hab : a < b) (G : Gap D l a b) :
    r' = succ D r := by
  obtain ⟨rfl, ha⟩ := hr
  refine eq_succ_iff'.2 ⟨hr'.1, a, b, ha, hr'.2, hab, G⟩

lemma eq_of_pos {r r' : Pass D} {l : Fin D.n} {x : ℝ}
    (hr : Pos r l x) (hr' : Pos r' l x) : r = r' := by
  apply Pass.eq_of_pt_eq
  calc
    r.pt = D.toFun l x := (pt_of_pos hr).symm
    _ = r'.pt := pt_of_pos hr'

/-- An interval `(x, y)` that meets `(a, b)` and has neither end in `(a, b)` covers it. -/
lemma lift_inside {a b x y z : ℝ} (hxz : x < z) (hzy : z < y) (hz : z ∈ Ioo a b)
    (hx : x ∉ Ioo a b) (hy : y ∉ Ioo a b) : x ≤ a ∧ b ≤ y := by
  constructor
  · refine not_lt.1 fun hc => hx ⟨hc, ?_⟩
    exact hxz.trans hz.2
  · refine not_lt.1 fun hc => hy ⟨?_, hc⟩
    exact hz.1.trans hzy

/-- The diagram meets the closed set `R` in two layered arcs, and its crossings in `R` are all
interior points of `R`. -/
structure Lay (E : PlaneDiagram) (R : Set (ℝ × ℝ)) where
  c : Fin 2 → Fin E.n
  (a b : Fin 2 → ℝ)
  lay : E.HasLayersIn R c a b
  closed : IsClosed R
  crossInt : ∀ z ∈ E.crossings ∩ R, z ∈ interior R

namespace Lay

variable (A : Lay D K)

lemma arc (j : Fin 2) : D.IsArcIn K (A.c j) (A.a j) (A.b j) :=
  A.lay.1 j

lemma start_fr (j : Fin 2) (n : ℤ) :
    (D.toFun (A.c j) (A.a j + n)).1 ∈ frontier K := by
  rw [toFun_add_int]
  exact (A.arc j).2.2.1

lemma stop_fr (j : Fin 2) (n : ℤ) :
    (D.toFun (A.c j) (A.b j + n)).1 ∈ frontier K := by
  rw [toFun_add_int]
  exact (A.arc j).2.2.2.1

include A in
lemma not_cross_of_fr {z : ℝ × ℝ} (hz : z ∈ frontier K) : z ∉ D.crossings :=
  fun hcr => hz.2 (A.crossInt z ⟨hcr, A.closed.frontier_subset hz⟩)

lemma lt_ab (j : Fin 2) : A.a j < A.b j :=
  (A.arc j).1

lemma int_of_mem {j : Fin 2} {l : Fin D.n} (hj : A.c j = l) {x : ℝ} {m : ℤ}
    (hx : x - m ∈ Ioo (A.a j) (A.b j)) : (D.toFun l x).1 ∈ interior K := by
  subst hj
  have hmid := (A.arc j).2.2.2.2.1 _ hx
  rwa [← toFun_add_int _ _ m, sub_add_cancel] at hmid

lemma mem_K {j : Fin 2} {x : ℝ} (hx : x ∈ Icc (A.a j) (A.b j)) :
    (D.toFun (A.c j) x).1 ∈ K := by
  rcases eq_or_lt_of_le hx.1 with e | hlo
  · rw [← e]
    exact A.closed.frontier_subset (A.arc j).2.2.1
  rcases eq_or_lt_of_le hx.2 with e | hhi
  · rw [e]
    exact A.closed.frontier_subset (A.arc j).2.2.2.1
  · exact interior_subset ((A.arc j).2.2.2.2.1 _ ⟨hlo, hhi⟩)

lemma mem_K_lift {j : Fin 2} {l : Fin D.n} (hj : A.c j = l) {x : ℝ} (n : ℤ)
    (hx : x - n ∈ Icc (A.a j) (A.b j)) : (D.toFun l x).1 ∈ K := by
  subst hj
  have hmid := A.mem_K hx
  rwa [← toFun_add_int _ (x - n) n, sub_add_cancel] at hmid

/-- A parameter at which `D` is in `K` is an integer translate of one in an arc's interval. -/
lemma mem_arc {l : Fin D.n} {x : ℝ} (hx : (D.toFun l x).1 ∈ K) :
    ∃ j, A.c j = l ∧ ∃ n : ℤ, x - n ∈ Icc (A.a j) (A.b j) := by
  have back : ∀ j y, y ∈ Icc (A.a j) (A.b j) → D.toFun (A.c j) y = D.toFun l x →
      ∃ j, A.c j = l ∧ ∃ n : ℤ, x - n ∈ Icc (A.a j) (A.b j) := by
    intro j y hy e
    rcases D.eq _ _ _ _ e with ⟨hj, n, hn⟩
    refine ⟨j, hj, n, ?_⟩
    rwa [hn, add_sub_cancel_right]
  have hxK : (D.toFun l x).1 ∈ D.image ∩ K :=
    ⟨mem_iUnion.2 ⟨l, x, rfl⟩, hx⟩
  rw [A.lay.2.1] at hxK
  rcases mem_iUnion.1 hxK with ⟨j, y, hy, hyx⟩
  by_cases e : D.toFun (A.c j) y = D.toFun l x
  · exact back j y hy e
  · -- two different strands meet here, and the arcs contain both of them
    have hcr : (D.toFun l x).1 ∈ D.crossings ∩ K := ⟨⟨_, _, _, _, hyx, rfl, e⟩, hx⟩
    obtain ⟨j₁, j₂, -, p, hp, q, hq, hpx, hqx, hpq⟩ := A.lay.2.2 _ hcr
    rcases D.no_triple l (A.c j₁) (A.c j₂) x p q hpx.symm hqx.symm with e' | e' | e'
    · exact back j₁ p hp e'.symm
    · exact back j₂ q hq e'.symm
    · rw [e'] at hpq
      exact absurd hpq (lt_irrefl _)

lemma mem_arc_int {l : Fin D.n} {x : ℝ} (hx : (D.toFun l x).1 ∈ interior K) :
    ∃ j, A.c j = l ∧ ∃ n : ℤ, x - n ∈ Ioo (A.a j) (A.b j) := by
  obtain ⟨j, hj, n, hn⟩ := A.mem_arc (interior_subset hx)
  subst hj
  have hmid : (D.toFun (A.c j) (x - n)).1 ∈ interior K := by
    rwa [← toFun_add_int _ (x - n) n, sub_add_cancel]
  refine ⟨j, rfl, n, lt_of_le_of_ne hn.1 ?_, lt_of_le_of_ne hn.2 ?_⟩
  · intro e
    rw [← e] at hmid
    exact (A.arc j).2.2.1.2 hmid
  · intro e
    rw [e] at hmid
    exact (A.arc j).2.2.2.1.2 hmid

/-- A parameter at which `D` is outside `int K` lies in no open translate of the interval of an
arc on that component. -/
lemma not_mem_lift {l : Fin D.n} {x : ℝ} (hx : (D.toFun l x).1 ∉ interior K)
    {k : Fin 2} (hkl : A.c k = l) (n : ℤ) : x ∉ Ioo (A.a k + n) (A.b k + n) := by
  intro hmem
  have hlo := hmem.1
  have hhi := hmem.2
  exact hx (A.int_of_mem hkl (m := n) ⟨by linarith, by linarith⟩)

lemma start_ne_stop (j : Fin 2) :
    D.toFun (A.c j) (A.a j) ≠ D.toFun (A.c j) (A.b j) := by
  intro hends
  rcases D.eq _ _ _ _ hends with ⟨-, n, hn⟩
  have hlen := (A.arc j).1
  have hlen' := (A.arc j).2.1
  have h₀ : (0 : ℝ) < n := by linarith
  have h₁ : (n : ℝ) < 1 := by linarith
  have z₀ : 0 < n := by exact_mod_cast h₀
  have z₁ : n < 1 := by exact_mod_cast h₁
  omega

end Lay

lemma Gap.trans' {l : Fin D.n} {a b d : ℝ} (G : Gap D l a b) (G' : Gap D l b d)
    (hb : a = b ∨ b = d ∨ (D.toFun l b).1 ∉ D.crossings) : Gap D l a d := by
  rcases hb with rfl | rfl | hb
  · exact G'
  · exact G
  · exact Gap.trans G G' hb

/-- Layered arcs such that arc `j` is on a crossing at one parameter only, namely `w j`. -/
structure Lay1 (E : PlaneDiagram) (R : Set (ℝ × ℝ)) extends Lay E R where
  w : Fin 2 → ℝ
  w_mem : ∀ j, w j ∈ Ioo (a j) (b j)
  w_cross : ∀ j, (E.toFun (c j) (w j)).1 ∈ E.crossings
  w_uniq : ∀ j x, x ∈ Icc (a j) (b j) → (E.toFun (c j) x).1 ∈ E.crossings → x = w j

namespace Lay1

variable (A : Lay1 D K)

/-- The one pass lying on arc `j`. -/
noncomputable def P (j : Fin 2) : Pass D :=
  Pass.mk' (A.c j) (A.w j) (A.w_cross j)

lemma pos_P (j : Fin 2) (n : ℤ) : Pos (A.P j) (A.c j) (A.w j + n) := by
  have h₀ : Pos (A.P j) (A.c j) (A.w j) := ⟨rfl, rfl⟩
  exact pos_add_int h₀ n

lemma gap_in (j : Fin 2) : Gap D (A.c j) (A.a j) (A.w j) :=
  fun x h₁ h₂ hx =>
    h₂.ne (A.w_uniq j x ⟨h₁.le, (h₂.trans (A.w_mem j).2).le⟩ hx)

lemma gap_out (j : Fin 2) : Gap D (A.c j) (A.w j) (A.b j) :=
  fun x h₁ h₂ hx =>
    h₁.ne' (A.w_uniq j x ⟨((A.w_mem j).1.trans h₁).le, h₂.le⟩ hx)

/-- From the point where arc `j` begins, the next pass is the one on that arc. -/
lemma enter (j : Fin 2) {l : Fin D.n} {x : ℝ}
    (hx : D.toFun l x = D.toFun (A.c j) (A.a j)) :
    ∃ y, x < y ∧ Gap D l x y ∧ Pos (A.P j) l y := by
  rcases D.eq _ _ _ _ hx.symm with ⟨rfl, n, rfl⟩
  have hlt := (A.w_mem j).1
  exact ⟨A.w j + n, by linarith, (A.gap_in j).add_int n, A.pos_P j n⟩

/-- Over a crossing, either `D` is outside `int K` or the parameter is a translate of some
`w j`. -/
lemma pass_cases {l : Fin D.n} {x : ℝ} (hx : (D.toFun l x).1 ∈ D.crossings) :
    (D.toFun l x).1 ∉ interior K ∨
      ∃ j, A.c j = l ∧ ∃ n : ℤ, x = A.w j + n := by
  by_cases hK : (D.toFun l x).1 ∈ interior K
  · right
    obtain ⟨j, rfl, n, hn⟩ := A.toLay.mem_arc_int hK
    have hcr : (D.toFun (A.c j) (x - n)).1 ∈ D.crossings := by
      rwa [← toFun_add_int _ (x - n) n, sub_add_cancel]
    have hw := A.w_uniq j (x - n) ⟨hn.1.le, hn.2.le⟩ hcr
    exact ⟨j, rfl, n, by linarith⟩
  · exact Or.inl hK

include A in
/-- A crossing-free stretch with both ends outside `int K` stays outside `int K`: to enter, it
would have to run through a whole arc. -/
lemma out_of_gap {l : Fin D.n} {x y a b : ℝ} (hax : a ≤ x) (hyb : y ≤ b)
    (G : Gap D l a b) (hx : (D.toFun l x).1 ∉ interior K)
    (hy : (D.toFun l y).1 ∉ interior K) :
    ∀ z ∈ Icc x y, (D.toFun l z).1 ∉ interior K := by
  intro z hz hzK
  have hxz : x < z := lt_of_le_of_ne hz.1 fun e => hx (by rwa [e])
  have hzy : z < y := lt_of_le_of_ne hz.2 fun e => hy (by rwa [← e])
  obtain ⟨j, rfl, n, hn⟩ := A.toLay.mem_arc_int hzK
  have hmem : z ∈ Ioo (A.a j + n) (A.b j + n) :=
    ⟨by linarith [hn.1], by linarith [hn.2]⟩
  have hx' := A.toLay.not_mem_lift hx (k := j) rfl n
  have hy' := A.toLay.not_mem_lift hy (k := j) rfl n
  obtain ⟨hlo, hhi⟩ := lift_inside hxz hzy hmem hx' hy'
  have hw₁ := (A.w_mem j).1
  have hw₂ := (A.w_mem j).2
  refine G (A.w j + n) (by linarith) (by linarith) ?_
  rw [toFun_add_int]
  exact A.w_cross j

end Lay1

section Switch

variable (Ln : Lay1 D K)
variable (Lp : Lay1 D' K)
variable (σ : Fin 2 → Fin 2)
variable (h : D'.orientedOutside K = D.orientedOutside K)
variable
  (hst : ∀ j, D.toFun (Ln.c j) (Ln.a j) = D'.toFun (Lp.c (σ j)) (Lp.a (σ j)))
  (hen : ∀ j, D.toFun (Ln.c j) (Ln.b j) = D'.toFun (Lp.c (σ j)) (Lp.b (σ j)))
variable (f : Pass D → Pass D')
variable
  (hoff : ∀ q : Pass D, q.pt.1 ∉ interior K → (f q).pt = q.pt)
  (hin : ∀ j, f (Ln.P j) = Lp.P (σ j))

include hin hoff hen in
lemma exit_data (q : Pass D) {a : ℝ} (ha : Int.fract a = q.t) :
    ∃ b, a ≤ b ∧ (D.toFun q.comp b).1 ∉ interior K ∧
      (b = a ∨ ∃ j, Ln.c j = q.comp ∧ ∃ n : ℤ, a = Ln.w j + n ∧ b = Ln.b j + n) ∧
      ∃ l x y, Pos (f q) l x ∧ D'.toFun l y = D.toFun q.comp b ∧ x ≤ y ∧
        (a < b → x < y) ∧ Gap D' l x y ∧
          (x = y ∨ (D'.toFun l y).1 ∉ D'.crossings) := by
  have hq : D.toFun q.comp a = q.pt := toFun_fract_eq (r := q) rfl ha
  have hcr : (D.toFun q.comp a).1 ∈ D.crossings := by
    rw [hq]
    exact q.2.2
  obtain hK | ⟨j, hj, n, hn⟩ := Ln.pass_cases hcr
  · -- outside `int K` there is no distance to cover
    have hqK : q.pt.1 ∉ interior K := by rwa [hq] at hK
    have hfq : D'.toFun (f q).comp (f q).t = D.toFun q.comp a := by
      rw [hq]
      exact hoff q hqK
    refine ⟨a, le_rfl, hK, Or.inl rfl, (f q).comp, (f q).t, (f q).t, ⟨rfl, fract_t _⟩, hfq,
      le_rfl, fun hlt => absurd hlt (lt_irrefl _), ?_, Or.inl rfl⟩
    intro z h₁ h₂
    exact absurd h₂ (lt_asymm h₁)
  · -- on arc `j`, travel to the end of the arc
    have hPj : Pos (Ln.P j) q.comp a := by
      rw [← hj, hn]
      exact Ln.pos_P j n
    have hqj : Pos q q.comp a := ⟨rfl, ha⟩
    have hqP : q = Ln.P j := eq_of_pos hqj hPj
    have hfq : Pos (f q) (Lp.c (σ j)) (Lp.w (σ j)) := by
      rw [hqP, hin]
      exact ⟨rfl, rfl⟩
    have hjoin : D'.toFun (Lp.c (σ j)) (Lp.b (σ j)) = D.toFun q.comp (Ln.b j + n) := by
      rw [← hj, toFun_add_int, hen]
    have hout : (D.toFun q.comp (Ln.b j + n)).1 ∉ interior K := by
      rw [← hj]
      exact (Ln.toLay.stop_fr j n).2
    have hedge : (D'.toFun (Lp.c (σ j)) (Lp.b (σ j))).1 ∈ frontier K :=
      (Lp.toLay.arc (σ j)).2.2.2.1
    have hwn := (Ln.w_mem j).2
    have hwp := (Lp.w_mem (σ j)).2
    have hab : a ≤ Ln.b j + n := by linarith
    exact ⟨Ln.b j + n, hab, hout, Or.inr ⟨j, hj, n, hn, rfl⟩,
      Lp.c (σ j), Lp.w (σ j), Lp.b (σ j), hfq, hjoin, hwp.le, fun _ => hwp,
      Lp.gap_out (σ j), Or.inr (Lp.toLay.not_cross_of_fr hedge)⟩

include hst hoff hin in
lemma entry_data (r : Pass D) {b : ℝ} (hb : Int.fract b = r.t) :
    ∃ a, a ≤ b ∧
      (D.toFun r.comp a).1 ∉ interior K ∧
      (a = b ∨ ∃ j, Ln.c j = r.comp ∧
        ∃ n : ℤ, b = Ln.w j + n ∧ a = Ln.a j + n) ∧
      ∀ l x, D'.toFun l x = D.toFun r.comp a →
        ∃ y, x ≤ y ∧ (a < b → x < y) ∧
          Pos (f r) l y ∧ Gap D' l x y ∧
            (x = y ∨ (D'.toFun l x).1 ∉ D'.crossings) := by
  have hpt : D.toFun r.comp b = r.pt := toFun_fract_eq (r := r) rfl hb
  have hcr : (D.toFun r.comp b).1 ∈ D.crossings := by
    rw [hpt]
    exact r.2.2
  obtain hK | ⟨j, hj, n, hn⟩ := Ln.pass_cases hcr
  · -- outside `int K` the pass is its own entry point
    have hrK : r.pt.1 ∉ interior K := by rwa [hpt] at hK
    refine ⟨b, le_rfl, hK, Or.inl rfl, fun l x hx => ?_⟩
    have hfr : (f r).pt = D'.toFun l x :=
      (hoff r hrK).trans (hpt.symm.trans hx.symm)
    exact ⟨x, le_rfl, fun hlt => absurd hlt (lt_irrefl _), pos_of_pt hfr,
      fun z h₁ h₂ => absurd h₂ (lt_asymm h₁), Or.inl rfl⟩
  · -- on arc `j`, the entry point is where the arc begins
    have hPj : Pos (Ln.P j) r.comp b := by
      rw [← hj, hn]
      exact Ln.pos_P j n
    have hrr : Pos r r.comp b := ⟨rfl, hb⟩
    have hr : r = Ln.P j := eq_of_pos hrr hPj
    have hlow : Ln.a j < Ln.w j := (Ln.w_mem j).1
    have hout : (D.toFun r.comp (Ln.a j + n)).1 ∉ interior K := by
      rw [← hj]
      exact (Ln.toLay.start_fr j n).2
    refine ⟨Ln.a j + n, by linarith, hout, Or.inr ⟨j, hj, n, hn, rfl⟩,
      fun l x hx => ?_⟩
    have hjoin : D'.toFun l x = D'.toFun (Lp.c (σ j)) (Lp.a (σ j)) := by
      rw [hx, ← hj, toFun_add_int]
      exact hst j
    obtain ⟨y, hxy, G, hy⟩ := Lp.enter (σ j) hjoin
    have hfr : Pos (f r) l y := by
      rw [hr, hin]
      exact hy
    have hedge : (D'.toFun (Lp.c (σ j)) (Lp.a (σ j))).1 ∈ frontier K :=
      (Lp.toLay.arc (σ j)).2.2.1
    refine ⟨y, hxy.le, fun _ => hxy, hfr, G, Or.inr ?_⟩
    rw [hjoin]
    exact Lp.toLay.not_cross_of_fr hedge

include hst hen h hoff hin in
/-- A map of passes that keeps the points off `int K` and takes arc passes to arc passes
commutes with passing to the successor. -/
theorem succ_comm (r : Pass D) :
    f (succ D r) = succ D' (f r) := by
  generalize hq : succ D r = q
  rcases eq_succ_iff'.1 hq.symm with ⟨hc, s, u, hs, hu, hsu, G⟩
  have hexit := exit_data Ln Lp σ hen f hoff hin r hs
  have hentry := entry_data Ln Lp σ hst f hoff hin q hu
  rw [hc] at hentry
  obtain ⟨b, hsb, hbK, hbs, l, x, y, hx, hyb, hxy, hxy', G₁, hy⟩ := hexit
  obtain ⟨a, hau, haK, hasu, hnext⟩ := hentry
  have hpt : D.toFun r.comp u = q.pt := toFun_fract_eq (r := q) hc hu
  -- an arc has a single pass, so we leave it before the next pass
  have hbu : b < u := by
    rcases hbs with e | ⟨j, hj, n, hn, hb⟩
    · rwa [e]
    · refine not_le.1 fun hub => ?_
      have hcr : (D.toFun (Ln.c j) (u - n)).1 ∈ D.crossings := by
        rw [hj, ← toFun_add_int _ (u - n) n, sub_add_cancel, hpt]
        exact q.2.2
      have hw := Ln.w_uniq j (u - n)
        ⟨by linarith [(Ln.w_mem j).1], by linarith⟩ hcr
      linarith
  -- and also before the next arc is entered
  have hba : b ≤ a := by
    rcases hasu with e | ⟨j, hj, n, hn, ha⟩
    · rw [e]
      exact hbu.le
    · exact not_lt.1 fun hab => Ln.toLay.not_mem_lift hbK hj n
        ⟨by linarith, by linarith [(Ln.w_mem j).2]⟩
  obtain ⟨x', hyx, hyx', hx', G₂⟩ :=
    transport h hba hyb (Ln.out_of_gap hsb hau G hbK haK) (G.mono hsb hau)
  obtain ⟨z, hxz, hxz', hz, G₃, hend⟩ := hnext l x' hx'
  have hlt : x < z := by
    refine not_le.1 fun hzx => ?_
    have e₁ : b ≤ s := not_lt.1 fun hcon => by linarith [hxy' hcon]
    have e₂ : a ≤ b := not_lt.1 fun hcon => by linarith [hyx' hcon]
    have e₃ : u ≤ a := not_lt.1 fun hcon => by linarith [hxz' hcon]
    linarith
  refine succ_of_pos hx hz hlt ?_
  exact (G₁.trans' G₂ (hy.imp_right Or.inr)).trans' G₃ (Or.inr hend)

end Switch

/-- Suppose that in `D'` one can go from the pass `r` to a point of `D`, then along `D` off
`int K` without meeting a pass, and from there to the pass `r'`. Then `r'` is the successor of
`r`. -/
lemma walk (hEq : D'.orientedOutside K = D.orientedOutside K)
    {r r' : Pass D'} {l' : Fin D'.n} {x y : ℝ}
    {l : Fin D.n} {a b : ℝ}
    (hr : Pos r l' x) (hxy : x ≤ y) (G₁ : Gap D' l' x y)
    (hy : x = y ∨ (D'.toFun l' y).1 ∉ D'.crossings)
    (hjoin : D'.toFun l' y = D.toFun l a) (hab : a ≤ b)
    (hfar : ∀ z ∈ Icc a b, (D.toFun l z).1 ∉ interior K)
    (G : Gap D l a b) (hlt : x < y ∨ a < b)
    (hr' : ∀ z, D'.toFun l' z = D.toFun l b →
      ∃ w, z ≤ w ∧ Pos r' l' w ∧
        Gap D' l' z w ∧
          (z = w ∨ (D'.toFun l' z).1 ∉ D'.crossings)) :
    r' = succ D' r := by
  obtain ⟨z, hyz, hyz', hz, G₂⟩ := transport hEq hab hjoin hfar G
  obtain ⟨w, hzw, hw, G₃, hzc⟩ := hr' z hz
  refine succ_of_pos hr hw ?_
    ((G₁.trans' G₂ (hy.imp_right Or.inr)).trans' G₃ (Or.inr hzc))
  rcases hlt with e | e
  · exact e.trans_le (hyz.trans hzw)
  · exact hxy.trans_lt ((hyz' e).trans_le hzw)

/-- When a component of `D` avoids `int K`, any component of `D'` that meets it at its base point
is contained in it. -/
lemma cover (hEq : D'.orientedOutside K = D.orientedOutside K)
    {l : Fin D.n} {l' : Fin D'.n} {c : ℝ}
    (hfar : ∀ x, (D.toFun l x).1 ∉ interior K)
    (hc : D'.toFun l' c = D.toFun l 0) (z : ℝ) :
    ∃ x, D'.toFun l' z = D.toFun l x := by
  have hunit : (0 : ℝ) ≤ 1 := zero_le_one
  have m₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, hunit⟩
  have m₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨hunit, le_rfl⟩
  obtain ⟨d, φ, hφ₀, hφ₁, -, hφ, hrange, hφv⟩ :=
    matching hEq hunit hc fun x _ => hfar x
  have hcd : c < d := by
    calc
      c = φ 0 := hφ₀.symm
      _ < φ 1 := hφ m₀ m₁ zero_lt_one
      _ = d := hφ₁
  have hturn : D.toFun l 1 = D.toFun l 0 := by
    simpa using toFun_add_int l 0 1
  have hback : D'.toFun l' c = D'.toFun l' d := by
    calc
      D'.toFun l' c = D.toFun l 0 := hc
      _ = D.toFun l 1 := hturn.symm
      _ = D'.toFun l' (φ 1) := (hφv 1 m₁).symm
      _ = D'.toFun l' d := by rw [hφ₁]
  -- so the stretch from `c` to `d` makes at least one full turn
  obtain ⟨-, n, hn⟩ := D'.eq _ _ _ _ hback
  have hn₀ : (0 : ℝ) < n := by linarith
  have hn₁ : (1 : ℤ) ≤ n := by
    have hpos : 0 < n := by exact_mod_cast hn₀
    omega
  have hn₂ : (1 : ℝ) ≤ n := by exact_mod_cast hn₁
  have hlo := Int.fract_nonneg (z - c)
  have hhi := Int.fract_lt_one (z - c)
  have hy : c + Int.fract (z - c) ∈ φ '' Icc 0 1 := by
    rw [hrange]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨x, hx, hxy⟩ := hy
  have hz : c + Int.fract (z - c) + (⌊z - c⌋ : ℤ) = z := by
    linarith [Int.fract_add_floor (z - c)]
  refine ⟨x, ?_⟩
  calc
    D'.toFun l' z = D'.toFun l' (c + Int.fract (z - c) + (⌊z - c⌋ : ℤ)) := by rw [hz]
    _ = D'.toFun l' (c + Int.fract (z - c)) := toFun_add_int _ _ _
    _ = D'.toFun l' (φ x) := by rw [hxy]
    _ = D.toFun l x := hφv x hx

/-- The components without passes that stay off `int K`. -/
noncomputable def freeOff (E : PlaneDiagram) (R : Set (ℝ × ℝ)) :
    Finset (Fin E.n) := by
  classical
  exact Finset.univ.filter fun l =>
    (∀ q : Pass E, q.comp ≠ l) ∧ ∀ x, (E.toFun l x).1 ∉ interior R

lemma card_freeOff_le
    (hEq : D'.orientedOutside K = D.orientedOutside K) :
    (freeOff D K).card ≤
      (freeOff D' K).card := by
  classical
  have mem_iff (E : PlaneDiagram) (l : Fin E.n) :
      l ∈ freeOff E K ↔
        (∀ q : Pass E, q.comp ≠ l) ∧ ∀ x, (E.toFun l x).1 ∉ interior K := by
    unfold freeOff
    rw [Finset.mem_filter]
    exact and_iff_right (Finset.mem_univ l)
  refine Finset.card_le_card_of_forall_subsingleton
    (fun (l : Fin D.n) (l' : Fin D'.n) => ∃ x, D'.toFun l' x = D.toFun l 0) ?_ ?_
  · intro l hl
    obtain ⟨hnone, hfar⟩ := (mem_iff D l).1 hl
    obtain ⟨l', c, hc, -⟩ := exists_of_oriented hEq.symm (hfar 0)
    have hcov := cover hEq hfar hc
    have hnone' : ∀ q : Pass D', q.comp ≠ l' := by
      rintro q rfl
      obtain ⟨x, hx⟩ := hcov q.t
      have hcr : (D.toFun l x).1 ∈ D'.crossings := by
        rw [← hx]
        exact q.2.2
      exact hnone (Pass.mk' l x (mem_crossings_of_off hEq (hfar x) hcr)) rfl
    refine ⟨l', (mem_iff D' l').2 ⟨hnone', fun z => ?_⟩, c, hc⟩
    obtain ⟨x, hx⟩ := hcov z
    rw [hx]
    exact hfar x
  · intro l' _ l₁ h₁ l₂ h₂
    obtain ⟨x₁, e₁⟩ := h₁.2
    obtain ⟨x₂, e₂⟩ := h₂.2
    have hfar₁ := ((mem_iff D l₁).1 (Finset.mem_coe.1 h₁.1)).2
    obtain ⟨x, hx⟩ := cover hEq hfar₁ e₁ x₂
    have hmeet : D.toFun l₂ 0 = D.toFun l₁ x := e₂.symm.trans hx
    rcases D.eq _ _ _ _ hmeet with ⟨hl, -⟩
    exact hl.symm

/-- The translate by `n` of arc `j` is on component `l` and lies within `[x, y]`. -/
def Lay.InArc (B : Lay D K) (l : Fin D.n) (x y : ℝ)
    (j : Fin 2) (n : ℤ) : Prop :=
  B.c j = l ∧
    x ≤ B.a j + n ∧
      B.b j + n ≤ y

lemma Lay.off_between (B : Lay D K) {l : Fin D.n} {x y : ℝ}
    (hx : (D.toFun l x).1 ∉ interior K)
    (hy : (D.toFun l y).1 ∉ interior K)
    (hnone : ∀ j, ∀ n : ℤ, B.InArc l x y j n → False)
    (z : ℝ) (hz : z ∈ Icc x y) :
    (D.toFun l z).1 ∉ interior K := by
  intro hzK
  have hxz : x < z := lt_of_le_of_ne hz.1 fun e => hx (by rwa [e])
  have hzy : z < y := lt_of_le_of_ne hz.2 fun e => hy (by rwa [← e])
  rcases B.mem_arc_int hzK with ⟨j, hj, n, hn⟩
  have hmem : z ∈ Ioo (B.a j + n) (B.b j + n) := by
    have hlo := hn.1
    have hhi := hn.2
    exact ⟨by linarith, by linarith⟩
  have hx' := B.not_mem_lift hx hj n
  have hy' := B.not_mem_lift hy hj n
  obtain ⟨hlo, hhi⟩ := lift_inside hxz hzy hmem hx' hy'
  exact hnone j n ⟨hj, hlo, hhi⟩

lemma Lay.InArc.unique (B : Lay D K) {l : Fin D.n} {x y : ℝ}
    (hxy : y ≤ x + 1) {j : Fin 2} {n n' : ℤ}
    (hn : B.InArc l x y j n)
    (hn' : B.InArc l x y j n') :
    n = n' := by
  have hlen := B.lt_ab j
  rcases hn with ⟨-, h₁, h₂⟩
  rcases hn' with ⟨-, h₃, h₄⟩
  have r₁ : (n : ℝ) < n' + 1 := by linarith
  have r₂ : (n' : ℝ) < n + 1 := by linarith
  have z₁ : n < n' + 1 := by exact_mod_cast r₁
  have z₂ : n' < n + 1 := by exact_mod_cast r₂
  omega

lemma fin2_cases {i j : Fin 2} (hij : i ≠ j)
    (l : Fin 2) : l = i ∨ l = j := by
  omega

section Zero

variable (L0 : Lay D K)
variable (Lp : Lay1 D' K)
variable (τ : Fin 2 → Fin 2)
variable (h : D'.orientedOutside K = D.orientedOutside K)
variable (hno : D.crossings ∩ K = ∅)
variable
  (hst : ∀ j,
    D.toFun (L0.c j) (L0.a j) =
      D'.toFun (Lp.c (τ j)) (Lp.a (τ j)))
variable
  (hen : ∀ j,
    D.toFun (L0.c j) (L0.b j) =
      D'.toFun (Lp.c j) (Lp.b j))
variable (g : Pass D → Pass D')
variable (hg : ∀ q, (g q).pt = q.pt)

include hno in
lemma not_K {l : Fin D.n} {x : ℝ}
    (hx : (D.toFun l x).1 ∈ D.crossings) :
    (D.toFun l x).1 ∉ K := by
  intro hxK
  have hboth : (D.toFun l x).1 ∈ D.crossings ∩ K := ⟨hx, hxK⟩
  rw [hno] at hboth
  exact hboth

include hg in
lemma end_pass {l : Fin D.n} {l' : Fin D'.n}
    (r : Pass D) {b : ℝ} (hb : D.toFun l b = r.pt)
    (x : ℝ) (hx : D'.toFun l' x = D.toFun l b) :
    ∃ y, x ≤ y ∧
      Pos (g r) l' y ∧ Gap D' l' x y ∧
        (x = y ∨ (D'.toFun l' x).1 ∉ D'.crossings) := by
  have hr : (g r).pt = D'.toFun l' x :=
    (hg r).trans (hb.symm.trans hx.symm)
  exact ⟨x, le_rfl, pos_of_pt hr,
    fun z h₁ h₂ => absurd h₂ (lt_asymm h₁), Or.inl rfl⟩

include hst in
lemma end_arc {l : Fin D.n} {l' : Fin D'.n}
    {j : Fin 2} (hj : L0.c j = l) (n : ℤ)
    (x : ℝ) (hx : D'.toFun l' x = D.toFun l (L0.a j + n)) :
    ∃ y, x ≤ y ∧
      Pos (Lp.P (τ j)) l' y ∧ Gap D' l' x y ∧
        (x = y ∨ (D'.toFun l' x).1 ∉ D'.crossings) := by
  subst hj
  have hjoin : D'.toFun l' x = D'.toFun (Lp.c (τ j)) (Lp.a (τ j)) :=
    hx.trans ((toFun_add_int _ _ _).trans (hst j))
  have hedge : (D'.toFun (Lp.c (τ j)) (Lp.a (τ j))).1 ∈ frontier K :=
    (Lp.toLay.arc (τ j)).2.2.1
  have hfree : (D'.toFun l' x).1 ∉ D'.crossings := by
    rw [hjoin]
    exact Lp.toLay.not_cross_of_fr hedge
  obtain ⟨y, hxy, G, hy⟩ := Lp.enter (τ j) hjoin
  exact ⟨y, hxy.le, hy, G, Or.inr hfree⟩

include h hg in
lemma walk_from_pass (r : Pass D) {a b : ℝ}
    (ha : Int.fract a = r.t) (hab : a < b)
    (hfar : ∀ z ∈ Icc a b, (D.toFun r.comp z).1 ∉ interior K)
    (G : Gap D r.comp a b) {r' : Pass D'}
    (hr' : ∀ x, D'.toFun (g r).comp x = D.toFun r.comp b →
      ∃ y, x ≤ y ∧ Pos r' (g r).comp y ∧
        Gap D' (g r).comp x y ∧
          (x = y ∨ (D'.toFun (g r).comp x).1 ∉ D'.crossings)) :
    r' = succ D' (g r) := by
  have hpt : D.toFun r.comp a = r.pt := toFun_fract_eq (r := r) rfl ha
  have hjoin : D'.toFun (g r).comp (g r).t = D.toFun r.comp a := by
    rw [hpt]
    exact hg r
  have hgr : Pos (g r) (g r).comp (g r).t := ⟨rfl, fract_t _⟩
  exact walk h hgr le_rfl (fun z h₁ h₂ => absurd h₂ (lt_asymm h₁))
    (Or.inl rfl) hjoin hab.le hfar G (Or.inr hab) hr'

include h hen in
lemma walk_from_arc {j : Fin 2} {l : Fin D.n}
    (hj : L0.c j = l) (n : ℤ) {b : ℝ} (hb : L0.b j + n ≤ b)
    (hfar : ∀ z ∈ Icc (L0.b j + n) b,
      (D.toFun l z).1 ∉ interior K)
    (G : Gap D l (L0.b j + n) b)
    {r' : Pass D'}
    (hr' : ∀ x, D'.toFun (Lp.c j) x = D.toFun l b →
      ∃ y, x ≤ y ∧ Pos r' (Lp.c j) y ∧
        Gap D' (Lp.c j) x y ∧
          (x = y ∨ (D'.toFun (Lp.c j) x).1 ∉ D'.crossings)) :
    r' = succ D' (Lp.P j) := by
  subst hj
  have hjoin : D'.toFun (Lp.c j) (Lp.b j) = D.toFun (L0.c j) (L0.b j + n) :=
    (hen j).symm.trans (toFun_add_int _ _ _).symm
  have hedge : (D'.toFun (Lp.c j) (Lp.b j)).1 ∈ frontier K :=
    (Lp.toLay.arc j).2.2.2.1
  have hP : Pos (Lp.P j) (Lp.c j) (Lp.w j) := ⟨rfl, rfl⟩
  have hw : Lp.w j < Lp.b j := (Lp.w_mem j).2
  exact walk h hP hw.le (Lp.gap_out j)
    (Or.inr (Lp.toLay.not_cross_of_fr hedge)) hjoin hb hfar G (Or.inl hw) hr'

variable (X : D'.crossings)
variable (hX : X.1 ∈ interior K)
variable (hcr : ∀ j, (Lp.P j).cross = X)
variable
  (hpart : ∀ j,
    partner D' (Lp.P (τ j)) = Lp.P j)

include hno hg hX in
lemma cross_g_ne (q : Pass D) :
    (g q).cross ≠ X := by
  intro hqX
  have hsame : (g q).pt.1 = X.1 := congrArg Subtype.val hqX
  have hqK : q.pt.1 ∈ interior K := by
    rw [← hg q, hsame]
    exact hX
  exact not_K hno q.2.2 (interior_subset hqK)

include hcr hpart hX hg h hen hst hno in
/-- The order in which `D` runs through its passes is the one obtained from `D'` by the oriented
smoothing of `X`. -/
theorem succ_zero
    (hstarts : D.toFun (L0.c 0) (L0.a 0) ≠
      D.toFun (L0.c 1) (L0.a 1))
    (r : Pass D) :
    g (succ D r) = nxt X (g r) := by
  obtain ⟨r', hr'⟩ : ∃ r', r' = succ D r := ⟨_, rfl⟩
  rw [← hr']
  obtain ⟨hcomp, x, y, hx, hy, hxy, G⟩ := eq_succ_iff'.1 hr'
  have hrx : D.toFun r.comp x = r.pt := toFun_fract_eq (r := r) rfl hx
  have hry : D.toFun r.comp y = r'.pt := toFun_fract_eq hcomp hy
  -- the stretch runs between two crossings of `D`, and `K` contains none
  have cx : (D.toFun r.comp x).1 ∈ D.crossings := by
    rw [hrx]
    exact r.2.2
  have cy : (D.toFun r.comp y).1 ∈ D.crossings := by
    rw [hry]
    exact r'.2.2
  have kx := not_K hno cx
  have ky := not_K hno cy
  have ix : (D.toFun r.comp x).1 ∉ interior K := fun e => kx (interior_subset e)
  have iy : (D.toFun r.comp y).1 ∉ interior K := fun e => ky (interior_subset e)
  have hturn : y ≤ x + 1 := by
    refine not_lt.1 fun hcon => G (x + 1) (by linarith) hcon ?_
    have hone := toFun_add_int r.comp x 1
    rw [Int.cast_one] at hone
    rw [hone]
    exact cx
  have rims (j : Fin 2) (n : ℤ) (hj : L0.c j = r.comp) :
      (D.toFun r.comp (L0.a j + n)).1 ∉ interior K ∧
        (D.toFun r.comp (L0.b j + n)).1 ∉ interior K := by
    rw [← hj]
    exact ⟨(L0.start_fr j n).2, (L0.stop_fr j n).2⟩
  have hits (j : Fin 2) : ¬ (Lp.P j).cross ≠ X := fun hne => hne (hcr j)
  have away : (g r').cross ≠ X := cross_g_ne hno g hg X hX r'
  -- from `r` up to the arc that comes first
  have reach (j : Fin 2) (n : ℤ) (hj : L0.c j = r.comp)
      (lo : x ≤ L0.a j + n) (hi : L0.a j + n ≤ y)
      (hnone : ∀ i, ∀ z : ℤ, L0.InArc r.comp x (L0.a j + n) i z → False) :
      Lp.P (τ j) = succ D' (g r) := by
    have hlt : x < L0.a j + n := by
      refine lt_of_le_of_ne lo fun e => kx ?_
      rw [e, ← hj]
      exact L0.closed.frontier_subset (L0.start_fr j n)
    have off := L0.off_between ix (rims j n hj).1 hnone
    exact walk_from_pass h g hg r hx hlt off
      (G.mono le_rfl hi) (end_arc L0 Lp τ hst hj n)
  -- from the arc that comes last on to `r'`
  have depart (j : Fin 2) (n : ℤ) (hj : L0.c j = r.comp)
      (lo : x ≤ L0.b j + n) (hi : L0.b j + n ≤ y)
      (hnone : ∀ i, ∀ z : ℤ, L0.InArc r.comp (L0.b j + n) y i z → False) :
      g r' = succ D' (Lp.P j) := by
    have off := L0.off_between (rims j n hj).2 iy hnone
    exact walk_from_arc L0 Lp h hen hj n hi off
      (G.mono lo le_rfl) (end_pass g hg r' hry)
  -- the stretch runs through a single arc
  have single (j j' : Fin 2) (n : ℤ) (hjj : j ≠ j')
      (hin : L0.InArc r.comp x y j n)
      (hmiss : ∀ n' : ℤ, ¬ L0.InArc r.comp x y j' n') :
      g r' = nxt X (g r) := by
    have pin (i : Fin 2) (z : ℤ) (hz : L0.InArc r.comp x y i z) :
        i = j ∧ z = n := by
      rcases fin2_cases hjj i with rfl | rfl
      · exact ⟨rfl, Lay.InArc.unique L0 hturn hz hin⟩
      · exact (hmiss z hz).elim
    obtain ⟨hj, lo, hi⟩ := hin
    have hlen := L0.lt_ab j
    have e₁ : Lp.P (τ j) = succ D' (g r) := by
      refine reach j n hj lo (by linarith) ?_
      rintro i z ⟨hc, hlo, hhi⟩
      obtain ⟨rfl, rfl⟩ := pin i z ⟨hc, hlo, by linarith⟩
      linarith
    have e₂ : g r' = succ D' (Lp.P j) := by
      refine depart j n hj (by linarith) hi ?_
      rintro i z ⟨hc, hlo, hhi⟩
      obtain ⟨rfl, rfl⟩ := pin i z ⟨hc, by linarith, hhi⟩
      linarith
    unfold nxt
    rw [← e₁, if_neg (hits _), hpart, ← e₂, if_pos away]
  -- the stretch runs through arc `j` and then through arc `j'`
  have double (j j' : Fin 2) (n n' : ℤ) (hjj : j ≠ j')
      (hin : L0.InArc r.comp x y j n)
      (hin' : L0.InArc r.comp x y j' n')
      (hord : L0.a j + n < L0.a j' + n') :
      g r' = nxt X (g r) := by
    have pin (i : Fin 2) (z : ℤ) (hz : L0.InArc r.comp x y i z) :
        (i = j ∧ z = n) ∨ (i = j' ∧ z = n') := by
      rcases fin2_cases hjj i with rfl | rfl
      · exact Or.inl ⟨rfl, Lay.InArc.unique L0 hturn hz hin⟩
      · exact Or.inr ⟨rfl, Lay.InArc.unique L0 hturn hz hin'⟩
    obtain ⟨hj, lo, hi⟩ := hin
    obtain ⟨hj', lo', hi'⟩ := hin'
    have hlen := L0.lt_ab j
    have hlen' := L0.lt_ab j'
    have hsep : L0.b j + n ≤ L0.a j' + n' :=
      not_lt.1 fun hcon =>
        L0.not_mem_lift (rims j' n' hj').1 hj n ⟨hord, hcon⟩
    have e₁ : Lp.P (τ j) = succ D' (g r) := by
      refine reach j n hj lo (by linarith) ?_
      rintro i z ⟨hc, hlo, hhi⟩
      rcases pin i z ⟨hc, hlo, by linarith⟩ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · linarith
      · linarith
    have off := L0.off_between (rims j n hj).2 (rims j' n' hj').1 (by
      rintro i z ⟨hc, hlo, hhi⟩
      rcases pin i z ⟨hc, by linarith, by linarith⟩ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · linarith
      · linarith)
    have G' : Gap D r.comp (L0.b j + n) (L0.a j' + n') :=
      G.mono (by linarith) (by linarith)
    have e₂ : Lp.P (τ j') = succ D' (Lp.P j) :=
      walk_from_arc L0 Lp h hen hj n hsep off G'
        (end_arc L0 Lp τ hst hj' n')
    have e₃ : g r' = succ D' (Lp.P j') := by
      refine depart j' n' hj' (by linarith) hi' ?_
      rintro i z ⟨hc, hlo, hhi⟩
      rcases pin i z ⟨hc, by linarith, hhi⟩ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · linarith
      · linarith
    unfold nxt
    rw [← e₁, if_neg (hits _), hpart, ← e₂, if_neg (hits _), hpart, ← e₃]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rcases Classical.em (∃ n : ℤ, L0.InArc r.comp x y 0 n) with ⟨n, hn⟩ | hA
  · rcases Classical.em (∃ n' : ℤ, L0.InArc r.comp x y 1 n') with ⟨n', hn'⟩ | hB
    · have hdiff : L0.a 0 + n ≠ L0.a 1 + n' := by
        intro e
        apply hstarts
        calc
          D.toFun (L0.c 0) (L0.a 0) = D.toFun (L0.c 0) (L0.a 0 + n) :=
            (toFun_add_int _ _ _).symm
          _ = D.toFun (L0.c 1) (L0.a 1 + n') := by rw [hn.1, hn'.1, e]
          _ = D.toFun (L0.c 1) (L0.a 1) := toFun_add_int _ _ _
      by_cases hord : L0.a 0 + n < L0.a 1 + n'
      · exact double 0 1 n n' h01 hn hn' hord
      · exact double 1 0 n' n h01.symm hn' hn
          (lt_of_le_of_ne (not_lt.1 hord) hdiff.symm)
    · exact single 0 1 n h01 hn fun n' hn' => hB ⟨n', hn'⟩
  · rcases Classical.em (∃ n' : ℤ, L0.InArc r.comp x y 1 n') with ⟨n', hn'⟩ | hB
    · exact single 1 0 n' h01.symm hn' fun n hn => hA ⟨n, hn⟩
    · -- the stretch never enters `int K`
      have off := L0.off_between ix iy (by
        intro j n hn
        rcases fin2_cases h01 j with rfl | rfl
        · exact hA ⟨n, hn⟩
        · exact hB ⟨n, hn⟩)
      have e₁ : g r' = succ D' (g r) :=
        walk_from_pass h g hg r hx hxy off G (end_pass g hg r' hry)
      unfold nxt
      rw [← e₁, if_pos away]

end Zero

lemma free_iff {l : Fin D.n} :
    (∀ q : Pass D, q.comp ≠ l) ↔
      ∀ x, (D.toFun l x).1 ∉ D.crossings := by
  constructor
  · intro hnone x hx
    exact hnone (Pass.mk' l x hx) rfl
  · rintro hfree q rfl
    exact hfree q.t q.2.2

lemma free_of_period {l : Fin D.n} {x : ℝ}
    (hfree : ∀ z ∈ Icc x (x + 1),
      (D.toFun l z).1 ∉ D.crossings) :
    ∀ q : Pass D, q.comp ≠ l := by
  refine free_iff.2 fun z => ?_
  have hlo := Int.fract_nonneg (z - x)
  have hhi := Int.fract_lt_one (z - x)
  have hz : x + Int.fract (z - x) + (⌊z - x⌋ : ℤ) = z := by
    linarith [Int.fract_add_floor (z - x)]
  have key : D.toFun l z = D.toFun l (x + Int.fract (z - x)) := by
    calc
      D.toFun l z = D.toFun l (x + Int.fract (z - x) + (⌊z - x⌋ : ℤ)) := by rw [hz]
      _ = D.toFun l (x + Int.fract (z - x)) := toFun_add_int _ _ _
  rw [key]
  exact hfree _ ⟨by linarith, by linarith⟩

/-- A stretch that is not free of crossings has a first crossing on it. -/
lemma first_cross {l : Fin D.n} {a b : ℝ}
    (ha : (D.toFun l a).1 ∉ D.crossings)
    (hG : ¬ Gap D l a b) :
    ∃ x, a < x ∧ x < b ∧
      (D.toFun l x).1 ∈ D.crossings ∧
        Gap D l a x := by
  have hhit : ∃ y, a < y ∧ y < b ∧ (D.toFun l y).1 ∈ D.crossings := by
    by_contra hnone
    exact hG fun y h₁ h₂ h₃ => hnone ⟨y, h₁, h₂, h₃⟩
  obtain ⟨y, hay, hyb, hy⟩ := hhit
  have hclosed : IsClosed ((fun x => (D.toFun l x).1) ⁻¹' D.crossings) := by
    have hcont := (D.smooth l).continuous
    exact D.finite.isClosed.preimage hcont.fst
  have hIcc : IsCompact (Icc a y) := isCompact_Icc
  have hcompact := hIcc.inter_right hclosed
  obtain ⟨x, ⟨hx, hxc⟩, hmin⟩ :=
    hcompact.exists_isLeast ⟨y, ⟨hay.le, le_rfl⟩, hy⟩
  have hax : a < x := by
    refine lt_of_le_of_ne hx.1 fun e => ha ?_
    rw [e]
    exact hxc
  refine ⟨x, hax, hx.2.trans_lt hyb, hxc, ?_⟩
  intro z h₁ h₂ hz
  have hzy : z ≤ y := h₂.le.trans hx.2
  have hxz : x ≤ z := hmin ⟨⟨h₁.le, hzy⟩, hz⟩
  exact not_lt.2 hxz h₂

lemma card_free_eq_freeOff
    (B : Lay1 D K) :
    freeCount D =
      (freeOff D K).card := by
  classical
  unfold freeCount freeOff
  refine congrArg Finset.card (Finset.ext fun l => ?_)
  simp only [true_and, Finset.mem_univ, Finset.mem_filter]
  refine ⟨fun hnone => ⟨hnone, fun x hx => ?_⟩, fun hboth => hboth.1⟩
  obtain ⟨j, hj, -⟩ := B.toLay.mem_arc_int hx
  exact hnone (B.P j) hj

/-- The number of free components is the same before and after a crossing change. -/
lemma freeCount_switch
    (B : Lay1 D K) (B' : Lay1 D' K)
    (hEq : D'.orientedOutside K = D.orientedOutside K) :
    freeCount D = freeCount D' := by
  rw [card_free_eq_freeOff B, card_free_eq_freeOff B']
  exact (card_freeOff_le hEq).antisymm (card_freeOff_le hEq.symm)

section ZeroFree

variable (L0 : Lay D K)
variable (Lp : Lay1 D' K)
variable (τ : Fin 2 → Fin 2)
variable (h : D'.orientedOutside K = D.orientedOutside K)
variable (hno : D.crossings ∩ K = ∅)
variable
  (hst : ∀ j,
    D.toFun (L0.c j) (L0.a j) =
      D'.toFun (Lp.c (τ j)) (Lp.a (τ j)))
variable
  (hen : ∀ j,
    D.toFun (L0.c j) (L0.b j) =
      D'.toFun (Lp.c j) (Lp.b j))
variable (g : Pass D → Pass D')
variable (hg : ∀ q, (g q).pt = q.pt)

include hg hen hst h in
/-- Let a stretch off `int K` lead from the end of arc `j` to the start of arc `j'`. When it is
free of crossings, the pass of arc `j` is followed in `D'` by that of arc `τ j'`; when it is not,
a pass inherited from `D` follows. -/
lemma succ_stretch {j j' : Fin 2} {l : Fin D.n}
    (hj : L0.c j = l) (hj' : L0.c j' = l) (n n' : ℤ)
    (hle : L0.b j + n ≤ L0.a j' + n')
    (hfar : ∀ x ∈ Icc (L0.b j + n) (L0.a j' + n'),
      (D.toFun l x).1 ∉ interior K) :
    (Gap D l (L0.b j + n) (L0.a j' + n') →
        succ D' (Lp.P j) = Lp.P (τ j')) ∧
      (¬ Gap D l (L0.b j + n) (L0.a j' + n') →
        ∃ q, succ D' (Lp.P j) = g q) := by
  constructor
  · intro G
    refine Eq.symm ?_
    exact walk_from_arc L0 Lp h hen hj n hle hfar G
      (end_arc L0 Lp τ hst hj' n')
  · intro hG
    have hfree : (D.toFun l (L0.b j + n)).1 ∉ D.crossings := by
      rw [← hj]
      exact L0.not_cross_of_fr (L0.stop_fr j n)
    obtain ⟨x, hlo, hhi, hx, G⟩ := first_cross hfree hG
    have hpt : D.toFun l x = (Pass.mk' l x hx).pt := by simp
    refine ⟨Pass.mk' l x hx, Eq.symm ?_⟩
    exact walk_from_arc L0 Lp h hen hj n hlo.le
      (fun z hz => hfar z ⟨hz.1, hz.2.trans hhi.le⟩) G
      (end_pass g hg _ hpt)

lemma int_le_of_lt {n n' : ℤ}
    (hlt : (n : ℝ) < n' + 1) : n ≤ n' := by
  have hz : n < n' + 1 := by exact_mod_cast hlt
  omega

variable (X : D'.crossings)
variable (hX : X.1 ∈ interior K)
variable (hcr : ∀ j, (Lp.P j).cross = X)
variable
  (hPi : ∀ j j',
    Lp.P j = Lp.P j' → j = j')

include hno in
lemma not_cross_of_K {l : Fin D.n} {x : ℝ}
    (hx : (D.toFun l x).1 ∈ K) :
    (D.toFun l x).1 ∉ D.crossings := by
  intro hc
  exact not_K hno hc hx

include hPi hcr hX hg hen hst hno h in
/-- The pass of an arc is followed by the pass of an arc exactly when the stretch leading from
the one to the other is free of crossings; which arc follows is then forced. -/
lemma succ_stretch_iff {j j' : Fin 2} {l : Fin D.n}
    (hj : L0.c j = l) (hj' : L0.c j' = l) (n n' : ℤ)
    (hle : L0.b j + n ≤ L0.a j' + n')
    (hfar : ∀ x ∈ Icc (L0.b j + n) (L0.a j' + n'),
      (D.toFun l x).1 ∉ interior K) :
    (succ D' (Lp.P j) = Lp.P (τ j') ↔
        Gap D l (L0.b j + n) (L0.a j' + n')) ∧
      ∀ i, succ D' (Lp.P j) = Lp.P i →
        i = τ j' := by
  have hstep := succ_stretch L0 Lp τ h hst hen g hg hj hj' n n' hle hfar
  by_cases G : Gap D l (L0.b j + n) (L0.a j' + n')
  · have e₁ := hstep.1 G
    refine ⟨iff_of_true e₁ G, fun i e₂ => hPi i (τ j') ?_⟩
    exact e₂.symm.trans e₁
  · obtain ⟨q, hq⟩ := hstep.2 G
    have hnever (i : Fin 2) (e : succ D' (Lp.P j) = Lp.P i) : False := by
      refine cross_g_ne hno g hg X hX q ?_
      rw [← hq, e]
      exact hcr i
    exact ⟨iff_of_false (hnever (τ j')) G, fun i e => (hnever i e).elim⟩

include hX hcr hPi hno h hst hen hg in
/-- Counting free components after smoothing at `X`: all those of `D'` survive, and each loop that
the smoothing closes up at `X` adds one. -/
theorem freeCount_zero
    (t₀ : τ 0 = 1)
    (t₁ : τ 1 = 0)
    (hstarts :
      D.toFun (L0.c 0) (L0.a 0) ≠
        D.toFun (L0.c 1) (L0.a 1))
    (hnext :
      D.toFun (L0.c 1) (L0.a 1) ≠
        D.toFun (L0.c 0) (L0.b 0)) :
    freeCount D =
      freeCount D' +
        ((if succ D' (Lp.P 1) = Lp.P 0
            then 1 else 0) +
          (if succ D' (Lp.P 0) = Lp.P 1
            then 1 else 0) +
          (if succ D' (Lp.P 1) = Lp.P 1 ∧
              succ D' (Lp.P 0) = Lp.P 0
            then 1 else 0)) := by
  classical
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hab := L0.lt_ab
  have short (j : Fin 2) : L0.b j < L0.a j + 1 := (L0.arc j).2.1
  -- an arc runs through the interior of `K`
  have enters (j : Fin 2) : ∃ s, (D.toFun (L0.c j) s).1 ∈ interior K := by
    obtain ⟨s, hs⟩ := exists_between (hab j)
    exact ⟨s, (L0.arc j).2.2.2.2.1 s hs⟩
  -- a free component that meets the interior of `K` carries an arc
  have hsplit :
      freeCount D = (freeOff D K).card +
        (Finset.filter (fun l => ∀ q : Pass D, q.comp ≠ l)
          ({L0.c 0, L0.c 1} : Finset (Fin D.n))).card := by
    unfold freeCount
    rw [← Finset.card_filter_add_card_filter_not (p := fun l =>
      ∀ s, (D.toFun l s).1 ∉ interior K)]
    congr 2
    · ext l
      simp [freeOff]
    · ext l
      simp only [true_and, not_forall, not_not, Finset.mem_univ,
        Finset.mem_singleton, Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro ⟨hl, s, hs⟩
        obtain ⟨j, rfl, -⟩ := L0.mem_arc_int hs
        refine ⟨?_, hl⟩
        rcases fin2_cases h01 j with rfl | rfl
        exacts [Or.inl rfl, Or.inr rfl]
      · rintro ⟨rfl | rfl, hl⟩
        exacts [⟨hl, enters 0⟩, ⟨hl, enters 1⟩]
  have hkeep : freeCount D' = (freeOff D K).card :=
    (card_free_eq_freeOff Lp).trans
      ((card_freeOff_le h.symm).antisymm (card_freeOff_le h))
  rw [hsplit, ← hkeep]
  congr 1
  have rimA (j : Fin 2) (z : ℤ) {l : Fin D.n} (hl : L0.c j = l) :
      (D.toFun l (L0.a j + z)).1 ∉ interior K := by
    subst hl
    exact (L0.start_fr j z).2
  have rimB (j : Fin 2) (z : ℤ) {l : Fin D.n} (hl : L0.c j = l) :
      (D.toFun l (L0.b j + z)).1 ∉ interior K := by
    subst hl
    exact (L0.stop_fr j z).2
  -- translates of the arcs meet no crossing
  have onArc (j : Fin 2) (z : ℤ) {l : Fin D.n} (hl : L0.c j = l) {s : ℝ}
      (lo : L0.a j + z ≤ s) (hi : s ≤ L0.b j + z) :
      (D.toFun l s).1 ∉ D.crossings := by
    subst hl
    exact not_cross_of_K hno
      (L0.mem_K_lift rfl z ⟨by linarith, by linarith⟩)
  -- distinct integers are at least one apart
  have room (z z' : ℤ) (hz : (z : ℝ) < z') : (z : ℝ) + 1 ≤ z' := by
    have hint : z < z' := by exact_mod_cast hz
    have hint' : z + 1 ≤ z' := by omega
    exact_mod_cast hint'
  have pos1 (z : ℤ) (hz : (0 : ℝ) < z) : (1 : ℝ) ≤ z := by
    have hz' := room 0 z (by rwa [Int.cast_zero])
    rwa [Int.cast_zero, zero_add] at hz'
  -- what follows an arc, when the way to the next one stays off the interior of `K`
  have leg (j j' : Fin 2) {l : Fin D.n} (hj : L0.c j = l) (hj' : L0.c j' = l)
      (z z' : ℤ) (hle : L0.b j + z ≤ L0.a j' + z')
      (hclear : ∀ (i : Fin 2) (w : ℤ),
        ¬ L0.InArc l (L0.b j + z) (L0.a j' + z') i w) :=
    succ_stretch_iff L0 Lp τ h hno hst hen g hg X hX hcr hPi hj hj' z z' hle
      (L0.off_between (rimB j z hj) (rimA j' z' hj') hclear)
  by_cases hc : L0.c 0 = L0.c 1
  · -- one component carries both arcs: move arc `1` to just after the start of arc `0`
    obtain ⟨m, hm₁, hm₂⟩ :
        ∃ m : ℤ, L0.a 0 < L0.a 1 + m ∧
          L0.a 1 + m ≤ L0.a 0 + 1 := by
      have up := Int.le_ceil (L0.a 1 - L0.a 0)
      have down := Int.ceil_lt_add_one (L0.a 1 - L0.a 0)
      refine ⟨1 - ⌈L0.a 1 - L0.a 0⌉, ?_, ?_⟩ <;> push_cast <;> linarith
    have hlt₁ : L0.a 1 + m < L0.a 0 + 1 := by
      refine lt_of_le_of_ne hm₂ fun e => hstarts ?_
      calc
        D.toFun (L0.c 0) (L0.a 0)
            = D.toFun (L0.c 0) (L0.a 0 + ((1 : ℤ) : ℝ)) :=
          (toFun_add_int _ _ _).symm
        _ = D.toFun (L0.c 1) (L0.a 1 + m) := by rw [hc, Int.cast_one, e]
        _ = D.toFun (L0.c 1) (L0.a 1) := toFun_add_int _ _ _
    have hle₀ : L0.b 0 ≤ L0.a 1 + m := not_lt.1 fun hcon =>
      L0.not_mem_lift (rimA 1 m rfl) hc 0
        (by refine ⟨?_, ?_⟩ <;> push_cast <;> linarith)
    have hlt₀ : L0.b 0 < L0.a 1 + m :=
      lt_of_le_of_ne hle₀ fun e => hnext (by
        rw [hc, e]
        exact (toFun_add_int _ _ _).symm)
    have hle₁ : L0.b 1 + m ≤ L0.a 0 + 1 := not_lt.1 fun hcon =>
      L0.not_mem_lift (rimA 0 1 rfl) hc.symm m
        (by refine ⟨?_, ?_⟩ <;> push_cast <;> linarith)
    obtain ⟨s₁, u₁⟩ := leg 0 1 rfl hc.symm 0 m (by push_cast; linarith) (by
      rintro i w ⟨-, lo, hi⟩
      push_cast at lo hi
      rcases fin2_cases h01 i with rfl | rfl
      · have hw := pos1 w (by linarith [hab 0, hab 1])
        linarith [hab 0, hab 1]
      · have hw := room w m (by linarith [hab 0, hab 1])
        linarith [hab 0, hab 1])
    obtain ⟨s₂, u₂⟩ := leg 1 0 hc.symm rfl m 1 (by push_cast; linarith) (by
      rintro i w ⟨-, lo, hi⟩
      push_cast at lo hi
      rcases fin2_cases h01 i with rfl | rfl
      · have hw := pos1 w (by linarith [hab 0, hab 1])
        linarith [hab 0, hab 1]
      · have hw := room m w (by linarith [hab 0, hab 1])
        linarith [hab 0, hab 1])
    rw [t₁] at s₁ u₁
    rw [t₀] at s₂ u₂
    have hloop :
        succ D' (Lp.P 1) = Lp.P 1 ∧ succ D' (Lp.P 0) = Lp.P 0 ↔
          ∀ q : Pass D, q.comp ≠ L0.c 0 := by
      constructor
      · rintro ⟨e₂, e₁⟩
        have G₁ := s₁.1 e₁
        have G₂ := s₂.1 e₂
        refine free_of_period (x := L0.b 0) ?_
        rintro s ⟨lo, hi⟩
        by_cases p₁ : s ≤ L0.b 0
        · exact onArc 0 0 rfl (by push_cast; linarith [hab 0])
            (by push_cast; linarith)
        by_cases p₂ : s < L0.a 1 + m
        · exact G₁ s (by push_cast; linarith) p₂
        by_cases p₃ : s ≤ L0.b 1 + m
        · exact onArc 1 m hc.symm (by linarith) p₃
        by_cases p₄ : s < L0.a 0 + 1
        · exact G₂ s (by linarith) (by push_cast; linarith)
        · exact onArc 0 1 rfl (by push_cast; linarith)
            (by push_cast; linarith)
      · intro hall
        exact ⟨s₂.2 fun s _ _ => free_iff.1 hall s,
          s₁.2 fun s _ _ => free_iff.1 hall s⟩
    have hone :
        ({L0.c 0, L0.c 1} : Finset (Fin D.n)) =
          {L0.c 0} := by
      rw [← hc]
      simp
    have no₁ : ¬ succ D' (Lp.P 1) = Lp.P 0 := fun e => h01 (u₂ 0 e)
    have no₂ : ¬ succ D' (Lp.P 0) = Lp.P 1 := fun e => h01 (u₁ 1 e).symm
    rw [hone, Finset.filter_singleton, if_neg no₁, if_neg no₂]
    by_cases hall : ∀ q : Pass D, q.comp ≠ L0.c 0
    · rw [if_pos hall, if_pos (hloop.2 hall)]
      simp
    · rw [if_neg hall, if_neg fun e => hall (hloop.1 e)]
      simp
  · -- two components, each with one arc, and each closing up on its own
    have own (i j : Fin 2) (e : L0.c i = L0.c j) : i = j := by
      rcases fin2_cases h01 i with rfl | rfl <;>
        rcases fin2_cases h01 j with rfl | rfl
      exacts [rfl, (hc e).elim, (hc e.symm).elim, rfl]
    have lone (j : Fin 2) :
        (∀ q : Pass D, q.comp ≠ L0.c j) ↔
          Gap D (L0.c j) (L0.b j + ((0 : ℤ) : ℝ))
            (L0.a j + ((1 : ℤ) : ℝ)) := by
      refine ⟨fun hall s _ _ => free_iff.1 hall s,
        fun G => free_of_period (x := L0.b j) ?_⟩
      rintro s ⟨lo, hi⟩
      by_cases p₁ : s ≤ L0.b j
      · exact onArc j 0 rfl (by push_cast; linarith [hab j])
          (by push_cast; linarith)
      by_cases p₂ : s < L0.a j + 1
      · exact G s (by push_cast; linarith) (by push_cast; linarith)
      · exact onArc j 1 rfl (by push_cast; linarith)
          (by push_cast; linarith)
    have around (j : Fin 2) :=
      leg j j rfl rfl 0 1 (by push_cast; linarith [short j]) (by
        rintro i w ⟨e, lo, hi⟩
        obtain rfl := own i j e
        push_cast at lo hi
        have hw := pos1 w (by linarith [hab i])
        linarith [hab i])
    obtain ⟨s₀, u₀⟩ := around 0
    obtain ⟨s₁, u₁⟩ := around 1
    rw [t₀] at s₀ u₀
    rw [t₁] at s₁ u₁
    have d₀ := s₀.trans (lone 0).symm
    have d₁ := s₁.trans (lone 1).symm
    have hnot :
        ¬ (succ D' (Lp.P 1) = Lp.P 1 ∧
          succ D' (Lp.P 0) = Lp.P 0) :=
      fun e => h01 (u₁ 1 e.1).symm
    rw [Finset.filter_insert, Finset.filter_singleton, if_neg hnot]
    by_cases p₀ : ∀ q : Pass D, q.comp ≠ L0.c 0
    all_goals
      by_cases p₁ : ∀ q : Pass D, q.comp ≠ L0.c 1
      all_goals simp [p₀, p₁, d₀, d₁, hc]

end ZeroFree

lemma isClosed_of_disc
    (disc : CurveDiagram.IsClosedDisc (ℝ × ℝ) K) :
    IsClosed K := by
  obtain ⟨f, hf, rfl⟩ := disc
  have hball := isCompact_closedBall (0 : ℂ) 1
  haveI := isCompact_iff_compactSpace.1 hball
  exact (isCompact_range hf.continuous).isClosed

lemma arc_mem_K (closedK : IsClosed K)
    {l : Fin D.n} {s t v : ℝ}
    (harc : D.IsArcIn K l s t)
    (hmem : v ∈ Icc s t) :
    (D.toFun l v).1 ∈ K := by
  obtain ⟨-, -, hs, ht, hin, -⟩ := harc
  rcases eq_or_lt_of_le hmem.1 with rfl | h₁
  · exact closedK.frontier_subset hs
  rcases eq_or_lt_of_le hmem.2 with rfl | h₂
  · exact closedK.frontier_subset ht
  · exact interior_subset (hin v ⟨h₁, h₂⟩)

/-- When `y` is the only crossing in `K`, the layer data made of the two arcs through `y`, each
marked at its parameter over `y`. -/
def mkLay1 {y : ℝ × ℝ}
    (closedK : IsClosed K)
    (hy : y ∈ interior K)
    (uniq : D.crossings ∩ K = {y})
    {o : Fin D.n} {s : ℝ}
    {u : Fin D.n} {t s₀ s₁ t₀ t₁ : ℝ}
    (hcross : D.IsCrossing y o s u t)
    (hs : s ∈ Ioo s₀ s₁)
    (ht : t ∈ Ioo t₀ t₁)
    (lays : D.HasLayersIn K (m := 2)
      ![u, o] ![t₀, s₀] ![t₁, s₁]) :
    Lay1 D K where
  c := ![u, o]
  a := ![t₀, s₀]
  b := ![t₁, s₁]
  lay := lays
  closed := closedK
  crossInt z hz := by
    have hzy : z = y :=
      Set.mem_singleton_iff.1 ((Set.ext_iff.1 uniq z).1 hz)
    rw [hzy]
    exact hy
  w := ![t, s]
  w_mem j := by
    fin_cases j
    exacts [ht, hs]
  w_cross j := by
    have hyc : y ∈ D.crossings :=
      ⟨o, u, s, t, hcross.1, hcross.2.1,
        fun e => ne_of_gt hcross.2.2 (by rw [e])⟩
    fin_cases j
    · simpa [hcross.2.1] using hyc
    · simpa [hcross.1] using hyc
  w_uniq j v hv hvc := by
    have hvy : (D.toFun (![u, o] j) v).1 = y :=
      Set.mem_singleton_iff.1 ((Set.ext_iff.1 uniq _).1
        ⟨hvc, arc_mem_K closedK (lays.1 j) hv⟩)
    have hwy : (D.toFun (![u, o] j) (![t, s] j)).1 = y := by
      fin_cases j
      exacts [hcross.2.1, hcross.1]
    have hwI : ![t, s] j ∈ Icc (![t₀, s₀] j) (![t₁, s₁] j) := by
      fin_cases j
      exacts [⟨ht.1.le, ht.2.le⟩, ⟨hs.1.le, hs.2.le⟩]
    exact (lays.1 j).2.2.2.2.2 hv hwI (hvy.trans hwy.symm)

/-- If the single passes of the two arcs are different points of the link, then the arcs also
start at different points. -/
lemma Lay1.start_ne (B : Lay1 D K)
    (hpass :
      D.toFun (B.c 0) (B.w 0) ≠
        D.toFun (B.c 1) (B.w 1)) :
    D.toFun (B.c 0) (B.a 0) ≠
      D.toFun (B.c 1) (B.a 1) := by
  intro e
  obtain ⟨hc, z, hz⟩ := D.eq _ _ _ _ e
  -- arcs with a common start also stop together: neither stops inside the other
  have h₁ : B.b 1 ≤ B.b 0 + z := not_lt.1 fun hcon =>
    B.toLay.not_mem_lift (B.toLay.stop_fr 0 z).2 hc.symm 0
      (by refine ⟨?_, ?_⟩ <;> push_cast <;> linarith [B.toLay.lt_ab 0])
  have h₂ : B.b 0 + z ≤ B.b 1 := not_lt.1 fun hcon =>
    B.toLay.not_mem_lift (B.toLay.stop_fr 1 0).2 hc z
      (by refine ⟨?_, ?_⟩ <;> push_cast <;> linarith [B.toLay.lt_ab 1])
  have hback : D.toFun (B.c 0) (B.w 1 - z) = D.toFun (B.c 1) (B.w 1) := by
    have hturn := toFun_add_int (B.c 0) (B.w 1 - z) z
    rw [sub_add_cancel] at hturn
    rw [← hturn, hc]
  have hcross : (D.toFun (B.c 0) (B.w 1 - z)).1 ∈ D.crossings := by
    rw [hback]
    exact B.w_cross 1
  obtain ⟨lo, hi⟩ := B.w_mem 1
  have hsame : B.w 1 - z = B.w 0 :=
    B.w_uniq 0 (B.w 1 - z) ⟨by linarith, by linarith⟩ hcross
  refine hpass ?_
  rw [← hsame]
  exact hback

section Main

variable {K : Set (ℝ × ℝ)}
variable {x : ℝ × ℝ}
variable {Dp Dn D0 : PlaneDiagram}

/-- The skein relation for link codes: inside the disc we compare the arcs of the three diagrams,
and outside it we match the diagrams with one another. -/
theorem code_skein_main
    (triple : IsSkeinTriple K x Dp Dn D0) :
    ∃ k : Dp.crossings,
      k.1 = x ∧
        (code Dp).sign (orient Dp) k = 1 ∧
        Nonempty
          (LinkCode.OIso (orient Dn) ((orient Dp).switch k)) ∧
        Nonempty
          (LinkCode.OIso (orient D0) ((orient Dp).smooth k)) := by
  obtain ⟨offN, off0, signP, signN, discP, discN⟩ := id triple
  have closedK := isClosed_of_disc discP.1
  have inside : x ∈ interior K := discP.2.1
  have memP := mem_of_hasSign signP
  have memN := mem_of_hasSign signN
  -- arcs in the disc for each diagram, and how their endpoints correspond
  obtain ⟨l₁, s₁, l₀, s₀, _, _, _, _, crossP, in₁, in₀, layP⟩ :=
    layered_of_skein_pos triple
  obtain ⟨_, _, _, _, _, _, _, _, crossN, in₁', in₀', layN⟩ :=
    layered_of_skein_neg triple
  obtain ⟨⟨sN₀, tN₀, sN₁, tN₁⟩, noneZ, cZ, aZ, bZ, layZ, sZ₀, tZ₀, sZ₁, tZ₁⟩ :=
    ends_of_skein triple crossP in₁ in₀ layP
      crossN in₁' in₀' layN
  let A := mkLay1 closedK inside discP.2.2.1 crossP in₁ in₀ layP
  let N := mkLay1 closedK inside discN.2.2.1 crossN in₁' in₀' layN
  let Z : Lay D0 K :=
    ⟨cZ, aZ, bZ, layZ, closedK,
      fun y hy => False.elim ((Set.ext_iff.1 noneZ y).1 hy)⟩
  let v : Dp.crossings := ⟨x, memP⟩
  let w : Dn.crossings := ⟨x, memN⟩
  -- the lower pass lies on arc `0` and the upper pass on arc `1`
  obtain ⟨_, _, over₁, under₁⟩ := (isCrossing_iff (x := v)).1 crossP
  obtain ⟨_, _, over₂, under₂⟩ := (isCrossing_iff (x := w)).1 crossN
  have passP : A.P 0 = underPass v ∧ A.P 1 = overPass v := ⟨under₁, over₁⟩
  have passN : N.P 0 = underPass w ∧ N.P 1 = overPass w := ⟨under₂, over₂⟩
  obtain ⟨lowP, upP⟩ := passP
  obtain ⟨lowN, upN⟩ := passN
  let τ : Fin 2 → Fin 2 := ![1, 0]
  have atV : ∀ k, (A.P k).cross = v := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [lowP, cross_underPass]
    · rw [upP, cross_overPass]
  have flip₀ : partner Dp (A.P 1) = A.P 0 := by
    rw [upP, lowP]
    rfl
  have flip₁ : partner Dp (A.P 0) = A.P 1 := by
    rw [← flip₀, partner_partner]
  have flips : ∀ k, partner Dp (A.P (τ k)) = A.P k :=
    Fin.forall_fin_two.2 ⟨flip₀, flip₁⟩
  have distinct : A.P 0 ≠ A.P 1 := by
    intro e
    have hov : (underPass v).over = (overPass v).over := by
      rw [lowP.symm.trans (e.trans upP)]
    rw [underPass_over, overPass_over] at hov
    exact absurd hov (by decide)
  have inj (k l : Fin 2) (e : A.P k = A.P l) : k = l := by
    fin_cases k <;> fin_cases l
    exacts [rfl, (distinct e).elim, (distinct e.symm).elim, rfl]
  -- after smoothing, the arcs end where they did but have traded their starts
  have startsZ : ∀ k,
      D0.toFun (Z.c k) (Z.a k) = Dp.toFun (A.c (τ k)) (A.a (τ k)) :=
    Fin.forall_fin_two.2 ⟨sZ₀, sZ₁⟩
  have stopsZ : ∀ k,
      D0.toFun (Z.c k) (Z.b k) = Dp.toFun (A.c k) (A.b k) :=
    Fin.forall_fin_two.2 ⟨tZ₀, tZ₁⟩
  have startP := Lay1.start_ne A fun e => by
    have e' : Dp.toFun l₀ s₀ = Dp.toFun l₁ s₁ := e
    exact (ne_of_gt crossP.2.2) (by rw [e'])
  have apart : Dp.toFun (A.c 0) (A.a 0) ≠ Dp.toFun (A.c 0) (A.b 0) :=
    A.toLay.start_ne_stop 0
  have startZ : D0.toFun (Z.c 0) (Z.a 0) ≠ D0.toFun (Z.c 1) (Z.a 1) :=
    fun e => startP (sZ₁.symm.trans (e.symm.trans sZ₀))
  have nextZ : D0.toFun (Z.c 1) (Z.a 1) ≠ D0.toFun (Z.c 0) (Z.b 0) :=
    fun e => apart (sZ₁.symm.trans (e.trans tZ₀))
  -- the disc contains no pass of `D0`, so each of them is also a pass of `Dp`
  have outZ (r : Pass D0) : r.pt.1 ∉ interior K := fun hr =>
    not_K noneZ r.2.2 (interior_subset hr)
  let toP (r : Pass D0) : Pass Dp := (zeroEquiv' triple outZ r).1
  have toP_pt (r : Pass D0) : (toP r).pt = r.pt :=
    pt_tr off0 r (outZ r)
  refine code_skein_of triple outZ ?_
    (freeCount_switch N A offN.symm) ?_ ?_
  · intro r
    have inUp : (overPass w).pt.1 ∈ interior K := by
      rw [pt_fst_overPass]
      exact inside
    have inLow : (underPass w).pt.1 ∈ interior K := by
      rw [pt_fst_underPass]
      exact inside
    have swapLow : swapFun offN memP (N.P 0) = A.P 1 := by
      rw [lowN, upP, swapFun_in_eq offN memP inLow, underPass_over]
      rfl
    have swapUp : swapFun offN memP (N.P 1) = A.P 0 := by
      rw [upN, lowP, swapFun_in_eq offN memP inUp, overPass_over]
      rfl
    refine succ_comm N A τ offN.symm ?_ ?_ (negEquiv triple) ?_ ?_ r
    · exact Fin.forall_fin_two.2 ⟨sN₀, sN₁⟩
    · exact Fin.forall_fin_two.2 ⟨tN₀, tN₁⟩
    · intro s far
      have still : (swapFun offN memP s).pt = s.pt := by
        rw [swapFun_off offN memP far, pt_tr]
      exact still
    · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
      exacts [swapLow, swapUp]
  · intro r
    exact succ_zero Z A τ off0.symm noneZ startsZ stopsZ
      toP toP_pt v inside atV flips startZ r
  · have total :=
      freeCount_zero Z A τ off0.symm noneZ startsZ stopsZ
        toP toP_pt v inside atV inj rfl rfl startZ nextZ
    rw [upP, lowP] at total
    exact total

end Main

end Khovanov.PlaneDiagram.sc

open Khovanov PlaneDiagram Code in
/-- The link codes of a skein triple. The first diagram has a positive crossing at the given point;
switching it there yields the code of the second diagram, and smoothing it there, in the way the
orientation prescribes, yields the code of the third. -/
theorem Khovanov.PlaneDiagram.code_skein
    {S : Set (ℝ × ℝ)} {y : ℝ × ℝ}
    {E F G : PlaneDiagram}
    (skein : PlaneDiagram.IsSkeinTriple S y E F G) :
    ∃ k : E.crossings,
      k.1 = y ∧
        (code E).sign (orient E) k = 1 ∧
        Nonempty (LinkCode.OIso (orient F) ((orient E).switch k)) ∧
        Nonempty (LinkCode.OIso (orient G) ((orient E).smooth k)) :=
  Khovanov.PlaneDiagram.sc.code_skein_main skein
