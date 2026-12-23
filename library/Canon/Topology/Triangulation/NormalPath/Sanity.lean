/-
Tests for orientations and normal paths of ordered gluings.
-/
import Canon.Topology.Triangulation.NormalPath
import Canon.Topology.Triangulation.OrderedGluing.Sanity
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.GroupTheory.Perm.Sign

/-!
# Tests for normal paths

The double of a tetrahedron is oriented by opposite signs only; identified edges and consecutive
corners of a link curve are the same points of the glued space, and conversely edges with one
midpoint are identified; the figure-eight gluing has two edges of six tetrahedron edges each;
link curves are the paths in the open star of a vertex where simplices embed, with the path
crossing no triangle among them; values of the corner signs, their meaning in space, and their
agreement round a 1-simplex.
-/

namespace NormalPathSanity

open OrderedGluing OrderedGluingSanity

/-- The double is oriented by the signs `1, -1` and `-1, 1`, and not by equal signs. -/
theorem isOrientation_double : double.IsOrientation (![1, -1] : Fin 2 → ℤ) ∧
    double.IsOrientation (![-1, 1] : Fin 2 → ℤ) ∧
    ¬ double.IsOrientation (fun _ => 1) ∧ ¬ double.IsOrientation (fun _ => 0) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, fun h => ?_, fun h => ?_⟩
  · intro t; fin_cases t <;> decide
  · rintro ⟨t, i⟩; fin_cases t <;> fin_cases i <;> simp [double]
  · intro t; fin_cases t <;> decide
  · rintro ⟨t, i⟩; fin_cases t <;> fin_cases i <;> simp [double]
  · simpa [double] using h.2 ((0 : Fin 2), 0)
  · simpa using h.1 (0 : Fin 2)

/-- Every ordered gluing has an orientation. -/
theorem exists_isOrientation (K : OrderedGluing) : ∃ ε, K.IsOrientation ε := by
  obtain ⟨ε, hε⟩ := K.orientable
  refine ⟨fun t => ε t, fun t => ?_, fun f => ?_⟩
  · exact (Int.units_eq_one_or (ε t)).imp (fun e => by simp [e]) (fun e => by simp [e])
  · simpa using congrArg (Units.val : ℤˣ → ℤ) (hε f)

/-- The two signs at one triangle of an oriented gluing determine each other. -/
theorem sign_partner (K : OrderedGluing) (ε : Fin K.numTet → ℤ) (h : K.IsOrientation ε)
    (f : Fin K.numTet × Fin 4) (hi : (K.partner f).2 = f.2) : ε (K.partner f).1 = -ε f.1 := by
  have := h.2 f
  rw [hi] at this
  exact mul_right_cancel₀ (pow_ne_zero _ (by norm_num : (-1 : ℤ) ≠ 0)) (this.trans (neg_mul _ _).symm)

/-- Points at one vertex carried by a pairing are glued. -/
theorem toSpace_vertex_succAbove (K : OrderedGluing) (t : Fin K.numTet) (i : Fin 4) (k : Fin 3) :
    K.toSpace t (stdSimplex.vertex (i.succAbove k)) =
      K.toSpace (K.partner (t, i)).1
        (stdSimplex.vertex ((K.partner (t, i)).2.succAbove k)) := by
  refine Quot.sound ⟨i, ?_, rfl, fun j => ?_⟩
  · simp [stdSimplex.vertex, Pi.single_apply]
  · simp [stdSimplex.vertex, Pi.single_apply, Fin.succAbove_right_inj]

/-- Identified edges have the same end points in the glued space, and their ends keep their
order. -/
theorem edgeGlued_spec (K : OrderedGluing) {e e' : Fin K.numTet × Fin 4 × Fin 4}
    (h : K.EdgeGlued e e') :
    K.toSpace e.1 (stdSimplex.vertex e.2.1) = K.toSpace e'.1 (stdSimplex.vertex e'.2.1) ∧
      K.toSpace e.1 (stdSimplex.vertex e.2.2) = K.toSpace e'.1 (stdSimplex.vertex e'.2.2) ∧
      (e.2.1 < e.2.2 ↔ e'.2.1 < e'.2.2) := by
  induction h with
  | rel x y h =>
    obtain ⟨i, k, l, hk, hl, rfl⟩ := h
    rw [hk, hl]
    exact ⟨toSpace_vertex_succAbove K _ i k, toSpace_vertex_succAbove K _ i l,
      by simp [Fin.succAbove_lt_succAbove_iff]⟩
  | refl x => exact ⟨rfl, rfl, Iff.rfl⟩
  | symm x y _ ih => exact ⟨ih.1.symm, ih.2.1.symm, ih.2.2.symm⟩
  | trans x y z _ _ ih ih' => exact ⟨ih.1.trans ih'.1, ih.2.1.trans ih'.2.1, ih.2.2.trans ih'.2.2⟩

/-- In the double, an edge is identified with the same edge of the other tetrahedron. -/
theorem edgeGlued_double (a b : Fin 4) (hab : a ≠ b) :
    double.EdgeGlued ((0 : Fin 2), a, b) ((1 : Fin 2), a, b) := by
  obtain ⟨i, hia, hib⟩ : ∃ i : Fin 4, a ≠ i ∧ b ≠ i := by
    fin_cases a <;> fin_cases b <;> simp at hab <;> decide
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hia
  obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hib
  refine Relation.EqvGen.rel _ _ ⟨i, k, l, hk.symm, hl.symm, ?_⟩
  show _ = ((1 : Fin 2) - 0, i.succAbove k, i.succAbove l)
  rw [hk, hl]
  rfl

/-- The point `x` is the middle of the edge from `a` to `b`. -/
def IsMidpoint (x : stdSimplex ℝ (Fin 4)) (a b : Fin 4) : Prop :=
  ∀ j, x.1 j = if j = a ∨ j = b then 1 / 2 else 0

/-- Every edge has a midpoint. -/
theorem exists_isMidpoint (a b : Fin 4) (hab : a ≠ b) : ∃ x, IsMidpoint x a b :=
  ⟨⟨fun j => if j = a ∨ j = b then 1 / 2 else 0, fun j => by dsimp only; split_ifs <;> norm_num,
    by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero,
        show (Finset.univ.filter fun j => j = a ∨ j = b) = {a, b} by ext; simp,
        Finset.sum_pair hab]
      norm_num⟩, fun _ => rfl⟩

/-- A gluing step carries the midpoint of an edge to that of an identified edge. -/
theorem exists_edgeStep_of_glueStep (K : OrderedGluing)
    {p q : Fin K.numTet × stdSimplex ℝ (Fin 4)} (h : K.GlueStep p q) {a b : Fin 4} (hab : a < b)
    (hp : IsMidpoint p.2 a b) :
    ∃ a' b', a' < b' ∧ IsMidpoint q.2 a' b' ∧ K.EdgeStep (p.1, a, b) (q.1, a', b') := by
  obtain ⟨i, hi, hq, hk⟩ := h
  have hai : a ≠ i := by rintro rfl; simp [hp a] at hi
  have hbi : b ≠ i := by rintro rfl; simp [hp b] at hi
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hai
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hbi
  have hkl : k < l := Fin.succAbove_lt_succAbove_iff.1 hab
  set j := (K.partner (p.1, i)).2 with hj
  refine ⟨j.succAbove k, j.succAbove l, Fin.strictMono_succAbove _ hkl, fun c => ?_,
    ⟨i, k, l, rfl, rfl, by rw [hq, hj]⟩⟩
  have hp' := p.2.2.2
  have hq' := q.2.2.2
  rw [Fin.sum_univ_succAbove _ i] at hp'
  rw [Fin.sum_univ_succAbove _ j] at hq'
  simp only [hk] at hq'
  rcases Fin.eq_self_or_eq_succAbove j c with rfl | ⟨m, rfl⟩
  · simp only [Fin.ne_succAbove, or_self, if_false]
    linarith
  · rw [hk m, hp (i.succAbove m)]
    simp

/-- **Two edges are identified exactly when their midpoints are one point of the glued space.** -/
theorem edgeGlued_iff_toSpace_eq (K : OrderedGluing) (t t' : Fin K.numTet) {a b a' b' : Fin 4}
    (hab : a < b) (hab' : a' < b') {x x' : stdSimplex ℝ (Fin 4)} (hx : IsMidpoint x a b)
    (hx' : IsMidpoint x' a' b') :
    K.EdgeGlued (t, a, b) (t', a', b') ↔ K.toSpace t x = K.toSpace t' x' := by
  constructor
  · have key : ∀ e e', K.EdgeGlued e e' → e.2.1 < e.2.2 → ∀ x x',
        IsMidpoint x e.2.1 e.2.2 → IsMidpoint x' e'.2.1 e'.2.2 →
          K.toSpace e.1 x = K.toSpace e'.1 x' := by
      intro e e' h
      induction h with
      | rel u v h =>
        obtain ⟨i, k, l, hk, hl, rfl⟩ := h
        intro _ x x' hx hx'
        refine Quot.sound ⟨i, ?_, rfl, fun m => ?_⟩
        · rw [hx i]; simp [hk, hl, Fin.ne_succAbove]
        · rw [hx (i.succAbove m), hx' _, hk, hl]; simp
      | refl u =>
        intro _ x x' hx hx'
        rw [show x = x' from Subtype.ext (funext fun j => (hx j).trans (hx' j).symm)]
      | symm u v huv ih =>
        intro hv x x' hx hx'
        exact (ih ((edgeGlued_spec K huv).2.2.2 hv) x' x hx' hx).symm
      | trans u v w huv _ ih ih' =>
        intro hu x x' hx hx'
        have hv := (edgeGlued_spec K huv).2.2.1 hu
        obtain ⟨y, hy⟩ := exists_isMidpoint _ _ hv.ne
        exact (ih hu x y hx hy).trans (ih' hv y x' hy hx')
    exact fun h => key _ _ h hab x x' hx hx'
  · intro h
    let f : Fin K.numTet × stdSimplex ℝ (Fin 4) → Prop := fun p =>
      ∃ c d, c < d ∧ IsMidpoint p.2 c d ∧ K.EdgeGlued (t, a, b) (p.1, c, d)
    have hf : ∀ p q, K.GlueStep p q → f p = f q := fun p q hpq => propext
      ⟨fun ⟨c, d, hcd, hm, he⟩ =>
        let ⟨c', d', h₁, h₂, h₃⟩ := exists_edgeStep_of_glueStep K hpq hcd hm
        ⟨c', d', h₁, h₂, he.trans _ _ _ (Relation.EqvGen.rel _ _ h₃)⟩,
       fun ⟨c, d, hcd, hm, he⟩ =>
        let ⟨c', d', h₁, h₂, h₃⟩ :=
          exists_edgeStep_of_glueStep K (glueStep_symm K hpq) hcd hm
        ⟨c', d', h₁, h₂, he.trans _ _ _ (Relation.EqvGen.rel _ _ h₃)⟩⟩
    have hxx : f (t, x) = f (t', x') := congrArg (Quot.lift f hf) h
    obtain ⟨c, d, hcd, hm, he⟩ : f (t', x') :=
      hxx ▸ ⟨a, b, hab, hx, Relation.EqvGen.refl _⟩
    have hcd' : ∀ u, (u = c ∨ u = d) ↔ (u = a' ∨ u = b') := fun u => by
      have := (hm u).symm.trans (hx' u)
      split_ifs at this <;> simp_all
    have hs : c = a' ∧ d = b' := (by decide : ∀ c d a' b' : Fin 4, c < d → a' < b' →
      (∀ u, (u = c ∨ u = d) ↔ (u = a' ∨ u = b')) → c = a' ∧ d = b') c d a' b' hcd hab' hcd'
    obtain ⟨rfl, rfl⟩ := hs
    exact he

/-- Whether an edge of the figure-eight gluing is in the class of the edge `01` of the first
tetrahedron: `01`, `03`, `23` there and `02`, `12`, `13` in the second. -/
def inFirstClass (e : Fin 2 × Fin 4 × Fin 4) : Bool :=
  let s : ℕ := min e.2.1.val e.2.2.val * 4 + max e.2.1.val e.2.2.val
  if e.1 = 0 then s == 1 || s == 3 || s == 11 else s == 2 || s == 6 || s == 7

/-- **The figure-eight gluing has two edges**, each of six edges of tetrahedra. -/
theorem edgeGlued_figureEight_iff (e e' : Fin figureEight.numTet × Fin 4 × Fin 4)
    (he : e.2.1 < e.2.2) (he' : e'.2.1 < e'.2.2) :
    figureEight.EdgeGlued e e' ↔ inFirstClass e = inFirstClass e' := by
  have step : ∀ (t : Fin 2) (i : Fin 4) (k l : Fin 3),
      figureEight.EdgeGlued (t, i.succAbove k, i.succAbove l)
        ((1 - t : Fin 2), (i + 2).succAbove k, (i + 2).succAbove l) :=
    fun t i k l => Relation.EqvGen.rel _ _ ⟨i, k, l, rfl, rfl, rfl⟩
  have inv : ∀ u v, figureEight.EdgeGlued u v → inFirstClass u = inFirstClass v := by
    intro u v h
    induction h with
    | rel u v h =>
      obtain ⟨i, k, l, hk, hl, rfl⟩ := h
      rw [show u = (u.1, u.2.1, u.2.2) from rfl, hk, hl]
      exact (by decide : ∀ (t : Fin 2) (i : Fin 4) (k l : Fin 3),
        inFirstClass (t, i.succAbove k, i.succAbove l) =
          inFirstClass (1 - t, (i + 2).succAbove k, (i + 2).succAbove l)) u.1 i k l
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have rep : ∀ (t : Fin 2) (a b : Fin 4), a < b → figureEight.EdgeGlued (t, a, b)
      (if inFirstClass (t, a, b) then ((0 : Fin 2), 0, 1) else ((0 : Fin 2), 0, 2)) := by
    intro t a b hab
    fin_cases t <;> fin_cases a <;> fin_cases b <;> try exact absurd hab (by decide)
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.refl _
    · exact (step 0 1 0 2).trans _ _ _ (step 1 1 0 1)
    · exact (step 0 0 0 1).trans _ _ _ (step 1 3 0 1)
    · exact (step 0 0 0 2).trans _ _ _ (step 1 1 0 2)
    · exact (step 0 1 1 2).trans _ _ _ (step 1 0 0 1)
    · exact step 1 3 0 1
    · exact step 1 1 0 1
    · exact step 1 1 0 2
    · exact step 1 0 0 1
    · exact (step 1 2 1 2).trans _ _ _ ((step 0 1 1 2).trans _ _ _ (step 1 0 0 1))
    · exact (step 1 0 1 2).trans _ _ _ ((step 0 0 0 2).trans _ _ _ (step 1 1 0 2))
  refine ⟨inv e e', fun h => ?_⟩
  have h₁ := rep e.1 e.2.1 e.2.2 he
  have h₂ := rep e'.1 e'.2.1 e'.2.2 he'
  rw [show ((e'.1, e'.2.1, e'.2.2) : Fin 2 × Fin 4 × Fin 4) = e' from rfl, ← h] at h₂
  exact h₁.trans _ _ _ (h₂.symm _ _)

/-- A path round the edge `23` of the double: in by the triangle `0`, out by `1`, back. -/
def around : Fin 2 → Fin double.numTet × Fin 4 × Fin 4 :=
  ![((0 : Fin 2), 0, 1), ((1 : Fin 2), 1, 0)]

/-- It is a closed normal path and runs in the link of the vertex `2`, not of `0`; a single
passage that leaves by a triangle glued to another tetrahedron does not close up. -/
theorem around_spec : double.IsNormalPath around ∧
    double.IsLinkCurve around (fun _ => 2) ∧
    ¬ double.IsLinkCurve around (fun _ => 0) ∧
    ¬ double.IsNormalPath (m := 1) (fun _ => ((0 : Fin 2), 0, 1)) := by
  have h : double.IsNormalPath around := by
    intro k
    fin_cases k <;> rfl
  refine ⟨h, ⟨h, fun k => ?_⟩, fun h' => ?_, fun h' => ?_⟩
  · fin_cases k
    · exact ⟨by decide, 1, by decide, by decide⟩
    · exact ⟨by decide, 1, by decide, by decide⟩
  · exact (h'.2 (0 : Fin 2)).1 rfl
  · exact absurd (Prod.ext_iff.1 (h' 0)).1 (show (1 : Fin 2) - 0 ≠ 0 by decide)

/-- A passage may return through its entry triangle, a path may cross no triangle, and a path
through one triangle twice closes up only if it comes back to the same tetrahedron. -/
theorem isNormalPath_return (K : OrderedGluing) (t : Fin K.numTet) (i : Fin 4) :
    K.IsNormalPath ![(t, i, i), ((K.partner (t, i)).1, (K.partner (t, i)).2, (K.partner (t, i)).2)] ∧
      K.IsNormalPath (Fin.elim0 : Fin 0 → Fin K.numTet × Fin 4 × Fin 4) ∧
      ¬ K.IsNormalPath ![(t, i, i), (t, i, i)] := by
  refine ⟨fun k => ?_, fun k => k.elim0, fun h => K.partner_ne (t, i) ?_⟩
  · fin_cases k
    · simp
    · simp [K.partner_partner]
  · simpa using h 0

/-- The starting passage does not matter: a cyclic shift of a normal path is one. -/
theorem isNormalPath_shift (K : OrderedGluing) {m : ℕ}
    (γ : Fin m → Fin K.numTet × Fin 4 × Fin 4) :
    K.IsNormalPath (γ ∘ finRotate m) ↔ K.IsNormalPath γ :=
  ⟨fun h k => ((finRotate m).apply_symm_apply k) ▸ h ((finRotate m).symm k), fun h _ => h _⟩

/-- A path leaves a passage at the point where it enters the next: the points with the same
coordinates in the two glued triangles are one point of the glued space. -/
theorem isNormalPath_crossing (K : OrderedGluing) {m : ℕ}
    {γ : Fin m → Fin K.numTet × Fin 4 × Fin 4} (h : K.IsNormalPath γ) (k : Fin m) (l : Fin 3) :
    K.toSpace (γ k).1 (stdSimplex.vertex ((γ k).2.2.succAbove l)) =
      K.toSpace (γ (finRotate m k)).1
        (stdSimplex.vertex ((γ (finRotate m k)).2.1.succAbove l)) := by
  rw [toSpace_vertex_succAbove K, h k]

/-- Two tetrahedra meeting in their triangles `2` and `3` give closed curves in the link of the
vertex `1`, begun on either side. -/
theorem isLinkCurve_pair (K : OrderedGluing) (s t : Fin K.numTet)
    (h₃ : K.partner (s, 3) = (t, 3)) (h₂ : K.partner (t, 2) = (s, 2)) :
    K.IsLinkCurve (m := 2) ![(s, 2, 3), (t, 3, 2)] (fun _ => 1) ∧
      K.IsLinkCurve (m := 2) ![(t, 3, 2), (s, 2, 3)] (fun _ => 1) := by
  refine ⟨⟨fun k => ?_, fun k => ?_⟩, ⟨fun k => ?_, fun k => ?_⟩⟩ <;> fin_cases k <;>
    first
      | simpa using h₃
      | simpa using h₂
      | exact ⟨by simp, 1, by simp [Fin.succAbove], by simp [Fin.succAbove]⟩

/-- Three tetrahedra glued in a ring give a closed normal path of three passages, in the order of
the gluing. -/
theorem isNormalPath_ring (K : OrderedGluing) (r s t : Fin K.numTet)
    (hr : K.partner (r, 1) = (s, 0)) (hs : K.partner (s, 1) = (t, 0))
    (ht : K.partner (t, 1) = (r, 0)) :
    K.IsNormalPath ![(r, 0, 1), (s, 0, 1), (t, 0, 1)] := by
  intro k
  fin_cases k
  exacts [by simpa using hr, by simpa using hs, by simpa using ht]

/-- Two tetrahedra glued from the triangle `3` of each to the triangle `1` of the other give a
normal path from `1` to `3` in each. -/
theorem isNormalPath_pair (K : OrderedGluing) (s t : Fin K.numTet)
    (hs : K.partner (s, 3) = (t, 1)) (ht : K.partner (t, 3) = (s, 1)) :
    K.IsNormalPath ![(s, 1, 3), (t, 1, 3)] := by
  intro k
  fin_cases k
  exacts [by simpa using hs, by simpa using ht]

/-- Opposite signs on mirror images orient: triangles glued to those with the same number, across
opposite signs. -/
theorem isOrientation_mirror (K : OrderedGluing) (ε : Fin K.numTet → ℤ)
    (hε : ∀ t, ε t = 1 ∨ ε t = -1)
    (h : ∀ f, (K.partner f).2 = f.2 ∧ ε (K.partner f).1 = -ε f.1) : K.IsOrientation ε :=
  ⟨hε, fun f => by rw [(h f).1, (h f).2]; ring⟩

/-- Two tetrahedra with the triangle `i` of the first glued to the triangle `i + 1` of the second,
the numbers being read modulo four. -/
def staggered : OrderedGluing where
  numTet := 2
  partner f := if f.1 = 0 then (1, f.2 + 1) else (0, f.2 - 1)
  partner_partner := by decide
  partner_ne := by decide

/-- Its orientations are the two constant choices of sign, as each step from `i` to `i + 1` changes
the sign `(-1)ⁱ`. -/
theorem isOrientation_staggered_iff (ε : Fin staggered.numTet → ℤ) :
    staggered.IsOrientation ε ↔ (ε = fun _ => 1) ∨ ε = fun _ => -1 := by
  constructor
  · intro h
    have e : ε (1 : Fin 2) = ε (0 : Fin 2) := by simpa [staggered] using h.2 ((0 : Fin 2), 0)
    rcases h.1 (0 : Fin 2) with h0 | h0
    · exact Or.inl <| funext fun t => by fin_cases t; exacts [h0, e.trans h0]
    · exact Or.inr <| funext fun t => by fin_cases t; exacts [h0, e.trans h0]
  · rintro (rfl | rfl) <;> refine ⟨fun _ => by simp, ?_⟩ <;> rintro ⟨t, i⟩ <;> fin_cases t <;>
      fin_cases i <;> decide

/-- Consecutive corners of a link curve are at one vertex of the glued space. -/
theorem isLinkCurve_vertex (K : OrderedGluing) {m : ℕ}
    (γ : Fin m → Fin K.numTet × Fin 4 × Fin 4) (a : Fin m → Fin 4)
    (h : K.IsLinkCurve γ a) (k : Fin m) :
    K.toSpace (γ k).1 (stdSimplex.vertex (a k)) =
      K.toSpace (γ (finRotate m k)).1 (stdSimplex.vertex (a (finRotate m k))) := by
  obtain ⟨l, h₁, h₂⟩ := (h.2 k).2
  haveI := k.neZero
  rw [← finRotate_apply] at h₂
  rw [h₁, h₂, toSpace_vertex_succAbove K, h.1 k]

/-- All corners of a link curve are at one and the same vertex of the glued space. -/
theorem isLinkCurve_oneVertex (K : OrderedGluing) {m : ℕ}
    (γ : Fin m → Fin K.numTet × Fin 4 × Fin 4) (a : Fin m → Fin 4)
    (h : K.IsLinkCurve γ a) (k l : Fin m) :
    K.toSpace (γ k).1 (stdSimplex.vertex (a k)) = K.toSpace (γ l).1 (stdSimplex.vertex (a l)) := by
  obtain _ | n := m
  · exact k.elim0
  · suffices key : ∀ j, K.toSpace (γ j).1 (stdSimplex.vertex (a j)) =
        K.toSpace (γ 0).1 (stdSimplex.vertex (a 0)) from (key k).trans (key l).symm
    intro j
    induction j using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have e := isLinkCurve_vertex K γ a h i.castSucc
      rw [show finRotate (n + 1) i.castSucc = i.succ by simp] at e
      exact e.symm.trans ih

/-- Where triangles are glued to those with the same number, a link curve keeps its corner. -/
theorem isLinkCurve_mirror (K : OrderedGluing) (h : ∀ f, (K.partner f).2 = f.2) {m : ℕ}
    (γ : Fin m → Fin K.numTet × Fin 4 × Fin 4) (a : Fin m → Fin 4)
    (hγ : K.IsLinkCurve γ a) (k : Fin m) : a (finRotate m k) = a k := by
  obtain ⟨l, h₁, h₂⟩ := (hγ.2 k).2
  haveI := k.neZero
  rw [← finRotate_apply] at h₂
  have e := h ((γ k).1, (γ k).2.2)
  rw [hγ.1 k] at e
  rw [h₁, h₂, show (γ (finRotate m k)).2.1 = (γ k).2.2 from e]

/-- A path inside a tetrahedron, which crosses no triangle, is a link curve. -/
theorem isLinkCurve_empty (K : OrderedGluing) :
    K.IsLinkCurve (Fin.elim0 : Fin 0 → Fin K.numTet × Fin 4 × Fin 4) Fin.elim0 :=
  ⟨fun k => k.elim0, fun k => k.elim0⟩

/-- The starting passage of a link curve does not matter. -/
theorem isLinkCurve_shift (K : OrderedGluing) {m : ℕ}
    (γ : Fin m → Fin K.numTet × Fin 4 × Fin 4) (a : Fin m → Fin 4) :
    K.IsLinkCurve (γ ∘ finRotate m) (a ∘ finRotate m) ↔ K.IsLinkCurve γ a :=
  and_congr (isNormalPath_shift K γ) <| by
    obtain _ | n := m
    · exact ⟨fun _ k => k.elim0, fun _ k => k.elim0⟩
    · simp only [Function.comp_apply, finRotate_apply]
      exact ⟨fun h k => by simpa using h (k - 1), fun h k => h (k + 1)⟩

/-- A link curve run backwards, each passage from its exit to its entry, is a link curve at the
same corners. -/
theorem isLinkCurve_reverse (K : OrderedGluing) {m : ℕ}
    (γ : Fin m → Fin K.numTet × Fin 4 × Fin 4) (a : Fin m → Fin 4) (h : K.IsLinkCurve γ a) :
    K.IsLinkCurve (fun k => ((γ k.rev).1, (γ k.rev).2.2, (γ k.rev).2.1)) (a ∘ Fin.rev) := by
  have r : ∀ k : Fin m, finRotate m (finRotate m k).rev = k.rev := fun k => by
    obtain _ | n := m
    · exact k.elim0
    · simp [Fin.rev_add]
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have e := h.1 (finRotate m k).rev
    rw [r] at e
    simpa [K.partner_partner] using (congrArg K.partner e).symm
  · obtain ⟨l, h₁, h₂⟩ := (h.2 (finRotate m k).rev).2
    haveI := k.neZero
    rw [← finRotate_apply, r] at h₂
    rw [finRotate_apply] at h₁
    obtain ⟨l', h₃, -⟩ := (h.2 k.rev).2
    exact ⟨show a k.rev ≠ (γ k.rev).2.2 from h₃ ▸ Fin.succAbove_ne _ _, l, h₂, h₁⟩

/-- **With simplices that embed, link curves are the normal paths in the open star of a vertex**:
those crossing only triangles that have the vertex among their corners. -/
theorem exists_isLinkCurve_iff_star (K : OrderedGluing)
    (hK : ∀ t, Function.Injective fun i => K.toSpace t (stdSimplex.vertex i)) {m : ℕ}
    (γ : Fin m → Fin K.numTet × Fin 4 × Fin 4) (hγ : K.IsNormalPath γ) (v : K.Space) :
    (∃ a, K.IsLinkCurve γ a ∧ ∀ k, K.toSpace (γ k).1 (stdSimplex.vertex (a k)) = v) ↔
      ∀ k, (∃ l, K.toSpace (γ k).1 (stdSimplex.vertex ((γ k).2.1.succAbove l)) = v) ∧
        ∃ l, K.toSpace (γ k).1 (stdSimplex.vertex ((γ k).2.2.succAbove l)) = v := by
  constructor
  · rintro ⟨a, ha, hv⟩ k
    obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq (ha.2 k).1
    obtain ⟨l', hl', -⟩ := (ha.2 k).2
    exact ⟨⟨l, hl.symm ▸ hv k⟩, l', hl' ▸ hv k⟩
  · intro h
    choose l hl using fun k => (h k).1
    refine ⟨fun k => (γ k).2.1.succAbove (l k),
      ⟨hγ, fun k => ⟨Fin.succAbove_ne _ _, ?_⟩⟩, hl⟩
    obtain ⟨l', hl'⟩ := (h k).2
    haveI := k.neZero
    refine ⟨l', hK _ ((hl k).trans hl'.symm), hK _ ((hl _).trans ?_)⟩
    show v = _
    rw [← hl', toSpace_vertex_succAbove K, hγ k, finRotate_apply]

/-- The simplices of the double embed: its four vertices are different points. -/
theorem toSpace_vertex_double_injective (t : Fin double.numTet) :
    Function.Injective fun i => double.toSpace t (stdSimplex.vertex i) := by
  let f : Fin double.numTet × stdSimplex ℝ (Fin 4) → (Fin 4 → ℝ) := fun p => p.2.1
  have hf : ∀ p q, double.GlueStep p q → f p = f q := by
    rintro p q ⟨i, hi, -, hk⟩
    have hk : ∀ j, q.2.1 (i.succAbove j) = p.2.1 (i.succAbove j) := hk
    refine funext fun c => ?_
    rcases Fin.eq_self_or_eq_succAbove i c with rfl | ⟨j, rfl⟩
    · have hp := p.2.2.2
      have hq := q.2.2.2
      rw [Fin.sum_univ_succAbove _ c] at hp hq
      simp only [hk] at hq
      show p.2.1 c = q.2.1 c
      linarith
    · exact (hk j).symm
  intro i j h
  have h' := congrFun (congrArg (Quot.lift f hf) h) i
  simpa [f, toSpace, Pi.single_apply] using h'

/-- A link curve of the figure-eight gluing which changes its corner from `2` to `1`: all corners
there are one point of the glued space, yet labels in both triangles of each passage that the
gluing does not carry make no link curve. -/
theorem isLinkCurve_figureEight :
    figureEight.IsLinkCurve (m := 2)
        (![((0 : Fin 2), 0, 1), ((1 : Fin 2), 3, 2)] : Fin 2 → Fin 2 × Fin 4 × Fin 4) ![2, 1] ∧
      ¬ figureEight.IsLinkCurve (m := 2)
        (![((0 : Fin 2), 0, 1), ((1 : Fin 2), 3, 2)] : Fin 2 → Fin 2 × Fin 4 × Fin 4) ![2, 0] ∧
      ∀ (s t : Fin figureEight.numTet) (c d : Fin 4),
        figureEight.toSpace s (stdSimplex.vertex c) =
          figureEight.toSpace t (stdSimplex.vertex d) := by
  refine ⟨⟨fun k => ?_, fun k => ?_⟩, fun h => ?_,
    fun s t c d => (toSpace_vertex_figureEight s c).trans (toSpace_vertex_figureEight t d).symm⟩
  · fin_cases k <;> decide
  · fin_cases k
    · exact ⟨by decide, 1, by decide, by decide⟩
    · exact ⟨by decide, 1, by decide, by decide⟩
  · obtain ⟨l, h₁, h₂⟩ := (h.2 (0 : Fin 2)).2
    exact (show ∀ l : Fin 3, ¬ ((2 : Fin 4) = (1 : Fin 4).succAbove l ∧
      (0 : Fin 4) = (3 : Fin 4).succAbove l) by decide) l ⟨h₁, h₂⟩

/-- Six passages round the cusp of the figure-eight gluing: each corner is carried to the passage
after it, so the numbers `1, 2, 1, 0, 0, 0` of the corners follow this order. -/
theorem isLinkCurve_hexagon : figureEight.IsLinkCurve (m := 6)
    (![((0 : Fin 2), 0, 2), ((1 : Fin 2), 0, 1), ((0 : Fin 2), 3, 0), ((1 : Fin 2), 2, 1),
      ((0 : Fin 2), 3, 1), ((1 : Fin 2), 3, 2)] : Fin 6 → Fin 2 × Fin 4 × Fin 4)
    ![1, 2, 1, 0, 0, 0] := by
  refine ⟨fun k => ?_, fun k => ⟨?_, ?_⟩⟩
  · revert k; decide
  · revert k; decide
  · revert k; decide

/-- The far end of a passed edge is the fourth vertex. -/
theorem fourth_spec : ∀ a i j : Fin 4, a ≠ i → a ≠ j → i ≠ j →
    fourth a i j ≠ a ∧ fourth a i j ≠ i ∧ fourth a i j ≠ j := by
  decide

/-- In a positively ordered tetrahedron with vertices at the origin and the three unit points,
going from the side opposite `2` to that opposite `3` round the corner at `0` has the edge to `1`
on the left seen from `0`; the sign changes with the orientation and the direction. -/
theorem cornerSign_values : cornerSign 1 0 2 3 = 1 ∧ cornerSign 1 0 3 1 = 1 ∧
    cornerSign 1 1 2 3 = -1 ∧
    (∀ a i j : Fin 4, a ≠ i → a ≠ j → i ≠ j → ∀ ε : ℤ,
      cornerSign ε a j i = -cornerSign ε a i j ∧ cornerSign (-ε) a i j = -cornerSign ε a i j) := by
  refine ⟨by decide, by decide, by decide, fun a i j hai haj hij ε => ⟨?_, neg_mul _ _⟩⟩
  have key : ∀ a i j : Fin 4, a ≠ i → a ≠ j → i ≠ j →
      cornerSign 1 a j i = -cornerSign 1 a i j := by decide
  have e : ∀ b k l, cornerSign ε b k l = ε * cornerSign 1 b k l := fun b k l => by
    simp [cornerSign]
  rw [e, e, key a i j hai haj hij, mul_neg]

/-- The sign of the tetrahedron is a factor of the corner sign. -/
theorem cornerSign_eq_mul (ε : ℤ) (a i j : Fin 4) :
    cornerSign ε a i j = ε * cornerSign 1 a i j := by
  simp [cornerSign]

/-- **The corner sign is that of the order of the vertices**: the one at the corner, the far end of
the passed edge, and those opposite the entry and the exit. -/
theorem cornerSign_perm (ε : ℤ) (σ : Equiv.Perm (Fin 4)) :
    cornerSign ε (σ 0) (σ 2) (σ 3) = ε * Equiv.Perm.sign σ := by
  rw [cornerSign_eq_mul, (by decide : ∀ σ : Equiv.Perm (Fin 4),
    cornerSign 1 (σ 0) (σ 2) (σ 3) = Equiv.Perm.sign σ) σ]

/-- **The corner sign in space**: at the vertex `a` of a tetrahedron with vertices `v 0`, …, `v 3`,
whose order has the sign of its three edge vectors at `v 0`, the sign is that of the edge vectors
from `a` to the far end `c` of the passed edge, to `i` and to `j`. -/
theorem cornerSign_eq_sign_det (v : Fin 4 → Fin 3 → ℤ) (a c i j : Fin 4)
    (h : [a, c, i, j].Nodup) :
    cornerSign (Matrix.of ![v 1 - v 0, v 2 - v 0, v 3 - v 0]).det.sign a i j =
      (Matrix.of ![v c - v a, v i - v a, v j - v a]).det.sign := by
  have aux : ∀ {x y s t : ℤ}, t = s → x = y * s → x = y * t := fun h h' => h ▸ h'
  have key : (Matrix.of ![v c - v a, v i - v a, v j - v a]).det =
      (Matrix.of ![v 1 - v 0, v 2 - v 0, v 3 - v 0]).det * cornerSign 1 a i j := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val, Pi.sub_apply]
    revert h
    fin_cases a <;> fin_cases c <;> fin_cases i <;> fin_cases j <;> intro h <;>
      first
        | exact absurd h (by decide)
        | refine aux (s := 1) (by decide) ?_
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
          ring
        | refine aux (s := -1) (by decide) ?_
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
          ring
  rw [key, cornerSign_eq_mul, Int.sign_mul]
  congr 1
  simp [cornerSign]

/-- **Round a 1-simplex all corner signs agree**: a closed path through an oriented gluing that runs
in the links of both ends `a` and `c` of the edges it passes, entering and leaving each tetrahedron
by different triangles, has one sign at all its corners. -/
theorem cornerSign_encircle (K : OrderedGluing) {ε : Fin K.numTet → ℤ} (hε : K.IsOrientation ε)
    {m : ℕ} {γ : Fin m → Fin K.numTet × Fin 4 × Fin 4} {a c : Fin m → Fin 4}
    (ha : K.IsLinkCurve γ a) (hc : K.IsLinkCurve γ c) (hac : ∀ k, a k ≠ c k)
    (hγ : ∀ k, (γ k).2.1 ≠ (γ k).2.2) (k l : Fin m) :
    cornerSign (ε (γ k).1) (a k) (γ k).2.1 (γ k).2.2 =
      cornerSign (ε (γ l).1) (a l) (γ l).2.1 (γ l).2.2 := by
  have step : ∀ (i j i' j' : Fin 4) (p q : Fin 3), p ≠ q →
      j.succAbove p ≠ i → j.succAbove q ≠ i → i ≠ j →
      i'.succAbove p ≠ j' → i'.succAbove q ≠ j' → i' ≠ j' →
      cornerSign 1 (j.succAbove p) i j * (-1) ^ (j : ℕ) =
        -(cornerSign 1 (i'.succAbove p) i' j' * (-1) ^ (i' : ℕ)) := by
    decide
  have exit {b : Fin m → Fin 4} (hb : K.IsLinkCurve γ b) (k : Fin m) : b k ≠ (γ k).2.2 := by
    obtain ⟨p, hp, -⟩ := (hb.2 k).2
    exact hp ▸ Fin.succAbove_ne _ _
  obtain _ | n := m
  · exact k.elim0
  suffices key : ∀ j, cornerSign (ε (γ j).1) (a j) (γ j).2.1 (γ j).2.2 =
      cornerSign (ε (γ 0).1) (a 0) (γ 0).2.1 (γ 0).2.2 from (key k).trans (key l).symm
  intro j
  induction j using Fin.induction with
  | zero => rfl
  | succ r ih =>
    rw [← ih]
    obtain ⟨p, hp, hp'⟩ := (ha.2 r.castSucc).2
    obtain ⟨q, hq, hq'⟩ := (hc.2 r.castSucc).2
    have o := hε.2 ((γ r.castSucc).1, (γ r.castSucc).2.2)
    rw [ha.1 r.castSucc] at o
    simp only [Fin.coeSucc_eq_succ, finRotate_apply] at hp' hq' o
    have s := step (γ r.castSucc).2.1 (γ r.castSucc).2.2 (γ r.succ).2.1 (γ r.succ).2.2 p q
      (fun h => hac r.castSucc (by rw [hp, hq, h])) (hp ▸ (ha.2 _).1) (hq ▸ (hc.2 _).1) (hγ _)
      (hp' ▸ exit ha _) (hq' ▸ exit hc _) (hγ _)
    rw [← hp, ← hp'] at s
    rw [cornerSign_eq_mul, cornerSign_eq_mul (ε (γ r.castSucc).1)]
    have sq (n : ℕ) : ((-1 : ℤ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
    have x := sq (γ r.castSucc).2.2
    have y := sq (γ r.succ).2.1
    generalize (-1 : ℤ) ^ ((γ r.castSucc).2.2 : ℕ) = X at *
    generalize (-1 : ℤ) ^ ((γ r.succ).2.1 : ℕ) = Y at *
    generalize cornerSign 1 (a r.succ) (γ r.succ).2.1 (γ r.succ).2.2 = S at *
    linear_combination S * Y * o - ε (γ r.castSucc).1 * X * s - ε (γ r.succ).1 * S * y +
      ε (γ r.castSucc).1 * cornerSign 1 (a r.castSucc) (γ r.castSucc).2.1 (γ r.castSucc).2.2 * x

/-- The path round the 1-simplex `01` of the figure-eight gluing, through the six edges identified
with it. -/
def encircling : Fin 6 → Fin figureEight.numTet × Fin 4 × Fin 4 :=
  ![((0 : Fin 2), 2, 3), ((1 : Fin 2), 1, 3), ((0 : Fin 2), 1, 2), ((1 : Fin 2), 0, 2),
    ((0 : Fin 2), 0, 1), ((1 : Fin 2), 3, 0)]

/-- It runs in the links of both ends of the 1-simplex; the signs `1` and `-1` orient the gluing,
and with them all corner signs are `1` as seen from one end and `-1` from the other. -/
theorem encircling_spec : figureEight.IsOrientation (![1, -1] : Fin 2 → ℤ) ∧
    figureEight.IsLinkCurve encircling ![0, 0, 0, 1, 2, 1] ∧
    figureEight.IsLinkCurve encircling ![1, 2, 3, 3, 3, 2] ∧
    ∀ k, cornerSign ((![1, -1] : Fin 2 → ℤ) (encircling k).1)
        ((![0, 0, 0, 1, 2, 1] : Fin 6 → Fin 4) k) (encircling k).2.1 (encircling k).2.2 = 1 ∧
      cornerSign ((![1, -1] : Fin 2 → ℤ) (encircling k).1)
        ((![1, 2, 3, 3, 3, 2] : Fin 6 → Fin 4) k) (encircling k).2.1 (encircling k).2.2 = -1 := by
  refine ⟨⟨?_, ?_⟩, ⟨fun k => ?_, fun k => ⟨?_, ?_⟩⟩, ⟨fun k => ?_, fun k => ⟨?_, ?_⟩⟩, ?_⟩
  · intro t; fin_cases t <;> decide
  · rintro ⟨t, i⟩; fin_cases t <;> fin_cases i <;> decide
  all_goals first | (revert k; decide) | decide

end NormalPathSanity
