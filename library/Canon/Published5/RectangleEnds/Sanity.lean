/-
Tests for the ends of the spaces of holomorphic rectangles.
-/
import Canon.Lemmas.HeegaardFloer.StandardPath
import Canon.Lemmas.Published5.BrokenEscape
import Canon.Lemmas.Published5.FoldedDisk
import Canon.Lemmas.Published5.SlitDisk.Broken
import Canon.Lemmas.Published5.SlitEnds
import Canon.Published5.HolomorphicRectangle.Sanity
import Canon.Published5.RectangleEnds

/-!
# Tests for `Published5.BrokenRectangle` and `Published5.IsRectangleEnd`

* Examples: the holomorphic rectangles in the plane that are sectors with a slit form a line, whose
  two ends are modelled on the only two broken rectangles.  For disks with a slit a disk breaks off
  at an end.
* Values: the quarter turn of the disk, and the fourth vertex after it.
* Properties: broken rectangles are limits of Whitney rectangles with their vertices, and all such
  limits are broken rectangles.  Holomorphic rectangles that converge to a broken one have no limit
  in their space.  Two ends modelled on one broken rectangle agree far out.
* Non-examples: the other end of the line, spaces of rectangles of bounded heights, and, for each of
  the six kinds, a broken rectangle that is the model of no end.
-/

noncomputable section

open Filter Metric Set
open HeegaardFloer FloerAnalysis FloerAnalysis.StripPath
open scoped Manifold ContDiff Topology

namespace Published5

namespace RectangleEndsSanity

section Limits

variable {X : Type*} [TopologicalSpace X]

/-- Value. The quarter turn takes at `i z` the value at `z`. -/
theorem isTurned_quarterTurn (u : C(closedBall (0 : ℂ) 1, X)) : IsTurned u (quarterTurn u) :=
  fun z z' h => congrArg u (Subtype.ext (by
    change -Complex.I * (z' : ℂ) = z
    rw [h, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]))

/-- Value. After a quarter turn the fourth vertex of the rectangle of height `h` has the strip
coordinates `(0, -dualHeight h)`. -/
theorem I_mul_fourthVertex {h : ℝ} (hh : 0 < h) :
    Complex.I * fourthVertex h = HeegaardFloer.stripPoint (0, -dualHeight h) := by
  rw [← coe_stripPoint_zero, (I_mul_stripPoint hh).1, coe_stripPoint_zero, turnHeight, dualHeight,
    neg_div, neg_neg]
  rfl

/-- The convergence in the coordinates of the strip. -/
theorem breaksInto_iff {u : ℕ → C(closedBall (0 : ℂ) 1, X)} {r : ℕ → ℝ}
    {f g : C(closedBall (0 : ℂ) 1, X)} : BreaksInto u r f g ↔ IsBroken u r f g := by
  have h1 : diskExtension f Complex.I = f topPoint := StripDisc.diskExtension_apply topPoint.2
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [h1]
  refine forall₂_congr fun U _ => exists_congr fun R => eventually_congr (Eventually.of_forall
    fun n => ⟨fun h t ht s => ?_, fun h s hs t ht => ?_⟩)
  · rw [← diskExtension_stripPoint_eq]
    exact h s s.2 t ht
  · have := h t ht ⟨s, hs⟩
    rwa [← diskExtension_stripPoint_eq] at this

variable [T2Space X] {A B C D : Set X} (hA : IsClosed A) (hB : IsClosed B) (hC : IsClosed C)
  (hD : IsClosed D) {x y v w : X}
include hA hB hC hD

/-- Property. A rectangle and a disk are a limit of Whitney rectangles exactly when the disk joins
the vertex where it breaks off to that of the rectangle. -/
theorem exists_breaksAtVertex_iff {d : C(closedBall (0 : ℂ) 1, X)}
    {q : ℝ × C(closedBall (0 : ℂ) 1, X)} (hq : 0 < q.1) :
    ((∃ p : ℕ → WhitneyRectangle A B C D x y v w, BreaksAtVertex d q (fun n => (p n).1) 0 1) ↔
      ∃ z, IsWhitneyDisk A B x z d ∧ IsWhitneyRectangle q.1 A B C D z y v w q.2) ∧
    ((∃ p : ℕ → WhitneyRectangle A B C D x y v w, BreaksAtVertex d q (fun n => (p n).1) 1 2) ↔
      ∃ z, IsWhitneyDisk B C y z d ∧ IsWhitneyRectangle q.1 A B C D x z v w q.2) ∧
    ((∃ p : ℕ → WhitneyRectangle A B C D x y v w, BreaksAtVertex d q (fun n => (p n).1) 2 3) ↔
      ∃ z, IsWhitneyDisk C D v z d ∧ IsWhitneyRectangle q.1 A B C D x y z w q.2) ∧
    ((∃ p : ℕ → WhitneyRectangle A B C D x y v w, BreaksAtVertex d q (fun n => (p n).1) 0 3) ↔
      ∃ z, IsWhitneyDisk A D z w d ∧ IsWhitneyRectangle q.1 A B C D x y v z q.2) := by
  simp only [BreaksAtVertex, breaksInto_iff]
  exact ⟨exists_breaks_first_iff hA hB hC hD hq,
    exists_breaks_second_iff hA hB hC hD isTurned_quarterTurn hq,
    exists_breaks_third_iff hA hB hC hD isTurned_quarterTurn hq,
    exists_breaks_fourth_iff hA hB hC hD hq⟩

/-- Property. Two triangles are a limit of tall, or of flat, Whitney rectangles exactly when they
meet in a vertex. -/
theorem exists_breaksTall_iff {f g : C(closedBall (0 : ℂ) 1, X)} :
    ((∃ p : ℕ → WhitneyRectangle A B C D x y v w, BreaksTall f g fun n => (p n).1) ↔
      ∃ z, IsWhitneyTriangle A B C x y z f ∧ IsWhitneyTriangle A C D z v w g) ∧
    ((∃ p : ℕ → WhitneyRectangle A B C D x y v w, BreaksFlat f g fun n => (p n).1) ↔
      ∃ z, IsWhitneyTriangle B C D y v z f ∧ IsWhitneyTriangle A B D x z w g) := by
  have h : dualHeight = fun h => -turnHeight h := funext fun h => neg_div _ _
  simp only [BreaksTall, BreaksFlat, breaksInto_iff, h]
  exact ⟨exists_breaks_tall_iff hA hB hC hD,
    exists_breaks_flat_iff hA hB hC hD isTurned_quarterTurn⟩

end Limits

/-! ### Broken rectangles and ends -/

section Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] [T2Space X]
  {P : Fin 4 → Fin 4 → ℝ → ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x}
  {K : Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x}
  {J : ℝ → ℂ → ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x} {T : Fin 4 → Set X} {x y v w : X}

/-- Property. A broken rectangle between closed subsets is a limit of Whitney rectangles with its
vertices. -/
theorem exists_isLimit (hT : ∀ i, IsClosed (T i)) (b : BrokenRectangle I P K J T x y v w) :
    ∃ p : ℕ → WhitneyRectangle (T 0) (T 1) (T 2) (T 3) x y v w, b.IsLimit fun n => (p n).1 := by
  have hv := fun {x y v w : X} {d : C(closedBall (0 : ℂ) 1, X)} {q : ℝ × C(closedBall (0 : ℂ) 1, X)}
    (hq : 0 < q.1) => exists_breaksAtVertex_iff (hT 0) (hT 1) (hT 2) (hT 3) (x := x) (y := y)
      (v := v) (w := w) (d := d) hq
  have ht := fun {f g : C(closedBall (0 : ℂ) 1, X)} => exists_breaksTall_iff (hT 0) (hT 1) (hT 2)
    (hT 3) (x := x) (y := y) (v := v) (w := w) (f := f) (g := g)
  cases b with
  | first z u q =>
    obtain ⟨⟨⟨φ, -, hu, -⟩, -⟩, ψ, hq, -⟩ := And.intro u.2 q.2
    exact (hv hq.1).1.2 ⟨z, hu, hq⟩
  | second z u q =>
    obtain ⟨⟨⟨φ, -, hu, -⟩, -⟩, ψ, hq, -⟩ := And.intro u.2 q.2
    exact (hv hq.1).2.1.2 ⟨z, hu, hq⟩
  | third z u q =>
    obtain ⟨⟨⟨φ, -, hu, -⟩, -⟩, ψ, hq, -⟩ := And.intro u.2 q.2
    exact (hv hq.1).2.2.1.2 ⟨z, hu, hq⟩
  | fourth z u q =>
    obtain ⟨⟨⟨φ, -, hu, -⟩, -⟩, ψ, hq, -⟩ := And.intro u.2 q.2
    exact (hv hq.1).2.2.2.2 ⟨z, hu, hq⟩
  | tall z f g =>
    obtain ⟨⟨φ, hf, -⟩, ψ, hg, -⟩ := And.intro f.2 g.2
    exact ht.1.2 ⟨z, hf, hg⟩
  | flat z f g =>
    obtain ⟨⟨φ, hf, -⟩, ψ, hg, -⟩ := And.intro f.2 g.2
    exact ht.2.2 ⟨z, hf, hg⟩

/-- Property. Conversely, a holomorphic rectangle and a holomorphic disk that is not constant form a
broken rectangle when Whitney rectangles with its vertices converge to them. -/
theorem exists_isLimit_iff_breaksAtVertex (hT : ∀ i, IsClosed (T i)) {i j : Fin 4}
    {d : C(closedBall (0 : ℂ) 1, X)} {q : ℝ × C(closedBall (0 : ℂ) 1, X)}
    (hd : ∃ a c, d ∈ breakingDisks I (P i j) (T i) (T j) a c)
    (hq : ∃ a b c e, q ∈ holomorphicRectangles I J T a b c e)
    (hp : ∃ p : ℕ → WhitneyRectangle (T 0) (T 1) (T 2) (T 3) x y v w,
      BreaksAtVertex d q (fun n => (p n).1) i j) :
    ∃ b : BrokenRectangle I P K J T x y v w, ∀ p, b.IsLimit p ↔ BreaksAtVertex d q p i j := by
  obtain ⟨a, c, ⟨φ, hP, -, -, hd⟩, hz⟩ := hd
  obtain ⟨_, _, _, _, _, hq, -, hs⟩ := hq
  have hv := exists_breaksAtVertex_iff (hT 0) (hT 1) (hT 2) (hT 3) (x := x) (y := y) (v := v)
    (w := w) (d := d) hq.1
  fin_cases i <;> fin_cases j <;> first | exact hp.choose_spec.elim | skip
  · obtain ⟨z, h1, h2⟩ := hv.1.1 hp
    exact ⟨.first z ⟨d, ⟨Quot.mk _ ⟨_, h1⟩, hP, h1, rfl, hd⟩, hz⟩
      ⟨q, Quotient.mk _ ⟨_, h2⟩, h2, rfl, hs⟩, fun p => Iff.rfl⟩
  · obtain ⟨z, h1, h2⟩ := hv.2.2.2.1 hp
    exact ⟨.fourth z ⟨d, ⟨Quot.mk _ ⟨_, h1⟩, hP, h1, rfl, hd⟩, hz⟩
      ⟨q, Quotient.mk _ ⟨_, h2⟩, h2, rfl, hs⟩, fun p => Iff.rfl⟩
  · obtain ⟨z, h1, h2⟩ := hv.2.1.1 hp
    exact ⟨.second z ⟨d, ⟨Quot.mk _ ⟨_, h1⟩, hP, h1, rfl, hd⟩, hz⟩
      ⟨q, Quotient.mk _ ⟨_, h2⟩, h2, rfl, hs⟩, fun p => Iff.rfl⟩
  · obtain ⟨z, h1, h2⟩ := hv.2.2.1.1 hp
    exact ⟨.third z ⟨d, ⟨Quot.mk _ ⟨_, h1⟩, hP, h1, rfl, hd⟩, hz⟩
      ⟨q, Quotient.mk _ ⟨_, h2⟩, h2, rfl, hs⟩, fun p => Iff.rfl⟩

/-- Property. Two holomorphic triangles form a broken rectangle when tall Whitney rectangles with
its vertices converge to them. -/
theorem exists_isLimit_iff_breaksTall (hT : ∀ i, IsClosed (T i))
    {f g : C(closedBall (0 : ℂ) 1, X)}
    (hf : ∃ a b c, f ∈ holomorphicTriangles I (K 0 1 2) (T 0) (T 1) (T 2) a b c)
    (hg : ∃ a b c, g ∈ holomorphicTriangles I (K 0 2 3) (T 0) (T 2) (T 3) a b c)
    (hp : ∃ p : ℕ → WhitneyRectangle (T 0) (T 1) (T 2) (T 3) x y v w,
      BreaksTall f g fun n => (p n).1) :
    ∃ b : BrokenRectangle I P K J T x y v w, ∀ p, b.IsLimit p ↔ BreaksTall f g p := by
  obtain ⟨⟨_, _, _, _, -, -, hf⟩, _, _, _, _, -, -, hg⟩ := And.intro hf hg
  obtain ⟨z, h1, h2⟩ := (exists_breaksTall_iff (hT 0) (hT 1) (hT 2) (hT 3)).1.1 hp
  exact ⟨.tall z ⟨f, Quot.mk _ ⟨_, h1⟩, h1, rfl, hf⟩ ⟨g, Quot.mk _ ⟨_, h2⟩, h2, rfl, hg⟩,
    fun p => Iff.rfl⟩

/-- Property. They also do when flat Whitney rectangles converge to them. -/
theorem exists_isLimit_iff_breaksFlat (hT : ∀ i, IsClosed (T i))
    {f g : C(closedBall (0 : ℂ) 1, X)}
    (hf : ∃ a b c, f ∈ holomorphicTriangles I (K 1 2 3) (T 1) (T 2) (T 3) a b c)
    (hg : ∃ a b c, g ∈ holomorphicTriangles I (K 0 1 3) (T 0) (T 1) (T 3) a b c)
    (hp : ∃ p : ℕ → WhitneyRectangle (T 0) (T 1) (T 2) (T 3) x y v w,
      BreaksFlat f g fun n => (p n).1) :
    ∃ b : BrokenRectangle I P K J T x y v w, ∀ p, b.IsLimit p ↔ BreaksFlat f g p := by
  obtain ⟨⟨_, _, _, _, -, -, hf⟩, _, _, _, _, -, -, hg⟩ := And.intro hf hg
  obtain ⟨z, h1, h2⟩ := (exists_breaksTall_iff (hT 0) (hT 1) (hT 2) (hT 3)).2.1 hp
  exact ⟨.flat z ⟨f, Quot.mk _ ⟨_, h1⟩, h1, rfl, hf⟩ ⟨g, Quot.mk _ ⟨_, h2⟩, h2, rfl, hg⟩,
    fun p => Iff.rfl⟩

/-- Property. Holomorphic rectangles that converge to a broken one have no limit in their space. -/
theorem not_tendsto {φ : RectangleClass (T 0) (T 1) (T 2) (T 3) x y v w}
    {b : BrokenRectangle I P K J T x y v w} {p : ℕ → ↥(rectangleModuli I J φ)}
    (hb : b.IsLimit fun n => (p n).1) (q : ↥(rectangleModuli I J φ)) : ¬Tendsto p atTop (𝓝 q) := by
  intro hpq
  have h1 := (continuous_fst.comp continuous_subtype_val).continuousAt.tendsto.comp hpq
  have h2 := (continuous_snd.comp continuous_subtype_val).continuousAt.tendsto.comp hpq
  have hq : Continuous fun u : C(closedBall (0 : ℂ) 1, X) => quarterTurn u :=
    ContinuousMap.continuous_precomp _
  have hlow : ∀ {r : ℕ → ℝ} {a : ℕ → C(closedBall (0 : ℂ) 1, X)} {c d w},
      BreaksInto (fun n => translate (-r n) (a n)) r d c → Tendsto a atTop (𝓝 w) →
        ¬∃ z, d z ≠ d 0 := fun {r a c d w} h ha ⟨z, hz⟩ => by
    have := (breaksInto_iff.1 h).eq_of_tendsto.2 (ha.congr fun n => by
      simpa using (translate_neg_translate (-r n) (a n)).symm)
    exact hz ((this z).trans (this 0).symm)
  cases b with
  | first z u _ =>
    obtain ⟨-, r, h⟩ := hb
    exact hlow h h2 u.2.2
  | second z u _ =>
    obtain ⟨-, r, h⟩ := hb
    exact hlow h ((hq.tendsto _).comp h2) u.2.2
  | third z u _ =>
    obtain ⟨-, r, h⟩ := hb
    refine hlow h (((hq.comp continuous_comp_diskShift).tendsto (q.1.1, q.1.2)).comp
      (h1.prodMk_nhds h2)) u.2.2
  | fourth z u _ =>
    obtain ⟨-, r, h⟩ := hb
    obtain ⟨z, hz⟩ := u.2.2
    have := (breaksInto_iff.1 h).eq_of_tendsto.1 h2
    exact hz ((this z).trans (this 0).symm)
  | tall => exact not_tendsto_nhds_of_tendsto_atTop hb.1 _ h1
  | flat =>
    exact q.2.choose.1.ne' (tendsto_nhds_unique h1
      ((tendsto_dualHeight_iff fun n => (p n).2.choose.1).1 hb.1))

variable {φ : RectangleClass (T 0) (T 1) (T 2) (T 3) x y v w}
  {b : BrokenRectangle I P K J T x y v w} {γ γ' : ℝ → ↥(rectangleModuli I J φ)}

omit [T2Space X] in
/-- Property. Two ends modelled on one broken rectangle agree far out. -/
theorem eventually_mem_image (h : IsRectangleEnd b γ) (h' : IsRectangleEnd b γ') (s : ℝ) :
    ∀ᶠ t in atTop, γ' t ∈ γ '' Ici s := by
  by_contra hn
  obtain ⟨t, ht, hs⟩ := exists_seq_forall_of_frequently (not_eventually.1 hn)
  obtain ⟨r, hr, he⟩ := (h.2 _).1 ((h'.2 _).2 ⟨t, ht, Eventually.of_forall fun _ => rfl⟩)
  obtain ⟨n, hn, e⟩ := ((hr.eventually_ge_atTop s).and he).exists
  exact hs n ⟨_, hn, e.symm⟩

omit [T2Space X] in
/-- Non-example. The other end of the line is not modelled on the same broken rectangle. -/
theorem not_isRectangleEnd_neg (h : IsRectangleEnd b γ) : ¬IsRectangleEnd b (γ ∘ Neg.neg) := by
  intro h'
  obtain ⟨t, ⟨s, hs, e⟩, ht⟩ := ((eventually_mem_image h h' 0).and (eventually_gt_atTop 0)).exists
  linarith [h.1.injective e, show 0 ≤ s from hs]

end Ends

/-! ### Sectors and disks with a slit -/

/-- Example. The holomorphic rectangles in the plane that are sectors with a slit form a line.
There are exactly two broken rectangles, and each of them is the model of one end of the line. -/
theorem exists_isRectangleEnd_slit :
    ∃ (b : Bool → BrokenRectangle 𝓘(ℝ, ℂ) (fun _ _ _ => rotation) (fun _ _ _ _ => rotation)
        (fun _ _ => rotation) SlitSector.edges (Complex.exp ((-(Real.pi / 3) : ℝ) * Complex.I)) 0 0
        (Complex.exp ((Real.pi / 3 : ℝ) * Complex.I)))
      (γ : ℝ ≃ₜ ↥(rectangleModuli 𝓘(ℝ, ℂ) (fun _ _ => rotation) SlitSector.slitClass)),
      Function.Bijective b ∧ IsRectangleEnd (b true) γ ∧ IsRectangleEnd (b false) (γ ∘ Neg.neg) ∧
        ∀ p : ↥(rectangleModuli 𝓘(ℝ, ℂ) (fun _ _ => rotation) SlitSector.slitClass),
          ∃ z, p.1.2 z ≠ p.1.2 0 := by
  obtain ⟨b, b', γ, h, h', hc⟩ := SlitSector.exists_isRectangleEnd_slitClass
  refine ⟨fun i => cond i b b', γ, ⟨fun i j hij => ?_, fun c => ?_⟩, h, h', fun p => ?_⟩
  · have hne : b ≠ b' := fun e => not_isRectangleEnd_neg h (e ▸ h')
    cases i <;> cases j
    exacts [rfl, (hne hij.symm).elim, (hne hij).elim, rfl]
  · obtain rfl | rfl := hc c
    exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
  · by_contra! hp
    obtain ⟨h0, h1⟩ := SlitSector.rectangleModuli_slitClass.subset p.2
    exact SlitSector.slit_ne_const h0 (p.1.2 0) (h1 ▸ ContinuousMap.ext hp)

/-- Example. The holomorphic rectangles that are disks with a slit form a line as well.  At one end
the slit cuts the disk into two half disks, one of which has broken off at the first vertex. -/
theorem exists_isRectangleEnd_slitDisk :
    ∃ (z : ℂ) (u : ↥(breakingDisks 𝓘(ℝ, ℂ) (fun _ => rotation) (SlitDisk.edges 0)
        (SlitDisk.edges 1) 1 z))
      (q : ↥(holomorphicRectangles 𝓘(ℝ, ℂ) (fun _ _ => rotation) SlitDisk.edges z
        (SlitDisk.circlePoint 1) (SlitDisk.circlePoint 2) 1)),
      IsRectangleEnd (P := fun _ _ _ => rotation) (K := fun _ _ _ _ => rotation) (.first z u q)
        SlitDisk.rectangleLine := by
  obtain ⟨_, ⟨z, u, q, rfl⟩, h⟩ := SlitDisk.exists_isRectangleEnd_slitDiskClass
  exact ⟨z, u, q, h⟩

/-! ### Spaces without these ends -/

section Missing

open ModelDisk (incl)

variable {P : Fin 4 → Fin 4 → ℝ → ∀ x : ℂ, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x}
  {K : Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : ℂ, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x}

/-- There is a broken rectangle in the plane with these vertices and any edges, and when only the
constant rectangles are holomorphic, no end is modelled on it. -/
def HasMissingEnd
    (P : Fin 4 → Fin 4 → ℝ → ∀ x : ℂ, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x)
    (K : Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : ℂ, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x)
    (x y v w : ℂ) : Prop :=
  ∃ b : BrokenRectangle 𝓘(ℝ, ℂ) P K (fun _ => rigidFamily) (fun _ => univ) x y v w,
    ∀ (φ : RectangleClass univ univ univ univ x y v w)
      (γ : ℝ → ↥(rectangleModuli 𝓘(ℝ, ℂ) (fun _ => rigidFamily) φ)), ¬IsRectangleEnd b γ

/-- This is so for every broken rectangle with different vertices. -/
theorem hasMissingEnd {x y v w : ℂ} (h : ¬(x = y ∧ y = v ∧ v = w))
    (b : BrokenRectangle 𝓘(ℝ, ℂ) P K (fun _ => rigidFamily) (fun _ => univ) x y v w) :
    HasMissingEnd P K x y v w := by
  refine ⟨b, fun φ γ _ => ?_⟩
  obtain ⟨hu, -, hs, hJ⟩ := (γ 0).2
  have hc := eq_of_isHolomorphic_rigidFamily hs hJ
  have h0 := RectangleSanity.coe_vertices hu.1
  exact h ⟨(hu.2.1.1 _ h0.1).symm.trans ((hc _ _).trans (hu.2.1.2.1 _ h0.2.1)),
    (hu.2.1.2.1 _ h0.2.1).symm.trans ((hc _ _).trans (hu.2.1.2.2.1 _ h0.2.2.1)),
    (hu.2.1.2.2.1 _ h0.2.2.1).symm.trans ((hc _ _).trans (hu.2.1.2.2.2 _ h0.2.2.2))⟩

/-- The inclusion of the disk can break off. -/
theorem incl_mem_breakingDisks :
    incl ∈ breakingDisks 𝓘(ℝ, ℂ) (fun _ => rotation) univ univ (-Complex.I) Complex.I := by
  have hW : IsWhitneyDisk univ univ (-Complex.I) Complex.I incl :=
    ⟨fun _ hz => hz, fun _ hz => hz, fun _ _ _ => mem_univ _, fun _ _ _ => mem_univ _⟩
  refine ⟨⟨Quot.mk _ ⟨_, hW⟩, PlaneModel.isAlmostComplexPath_constFamily (E := ℂ)
    (Complex.I • ContinuousLinearMap.id ℝ ℂ) fun v => ?_, hW, rfl, isHolomorphic_incl⟩,
    ⟨1, by simp⟩, fun h => one_ne_zero (α := ℂ) h⟩
  simp [← mul_assoc]

/-- The constant rectangles are holomorphic. -/
theorem const_mem_holomorphicRectangles
    (J : ℝ → ℂ → ∀ x : ℂ, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x) (c : ℂ) :
    (1, ContinuousMap.const _ c) ∈ holomorphicRectangles 𝓘(ℝ, ℂ) J (fun _ => univ) c c c c := by
  have hW : IsWhitneyRectangle 1 univ univ univ univ c c c c (ContinuousMap.const _ c) :=
    (RectangleSanity.isWhitneyRectangle_const_iff c).2
      ⟨one_pos, ⟨rfl, rfl, rfl, rfl⟩, mem_univ _, mem_univ _, mem_univ _, mem_univ _⟩
  exact ⟨Quotient.mk _ ⟨_, hW⟩, hW, rfl, isHolomorphic_const _ _⟩

/-- Non-example. When only the constant rectangles are holomorphic, the ends are missing at which a
disk breaks off at a vertex. -/
theorem hasMissingEnd_disk :
    (P 0 1 = (fun _ => rotation) → HasMissingEnd P K (-Complex.I) Complex.I Complex.I Complex.I) ∧
    (P 1 2 = (fun _ => rotation) → HasMissingEnd P K Complex.I (-Complex.I) Complex.I Complex.I) ∧
    (P 2 3 = (fun _ => rotation) → HasMissingEnd P K Complex.I Complex.I (-Complex.I) Complex.I) ∧
    (P 0 3 = (fun _ => rotation) →
      HasMissingEnd P K (-Complex.I) (-Complex.I) (-Complex.I) Complex.I) := by
  have hne := neg_I_ne_I
  have hd := incl_mem_breakingDisks
  have hq := const_mem_holomorphicRectangles fun _ => rigidFamily
  exact ⟨fun h => hasMissingEnd (fun h' => hne h'.1) (.first _ ⟨_, h ▸ hd⟩ ⟨_, hq _⟩),
    fun h => hasMissingEnd (fun h' => hne h'.2.1) (.second _ ⟨_, h ▸ hd⟩ ⟨_, hq _⟩),
    fun h => hasMissingEnd (fun h' => hne h'.2.2) (.third _ ⟨_, h ▸ hd⟩ ⟨_, hq _⟩),
    fun h => hasMissingEnd (fun h' => hne h'.2.2) (.fourth _ ⟨_, h ▸ hd⟩ ⟨_, hq _⟩)⟩

/-- Non-example. When only the constant rectangles are holomorphic, the ends are missing at which
the rectangle breaks into two triangles. -/
theorem hasMissingEnd_triangles :
    (K 0 1 2 = (fun _ => rotation) → HasMissingEnd P K (-Complex.I) (-1) Complex.I Complex.I) ∧
    (K 0 2 3 = (fun _ => rotation) → HasMissingEnd P K (-Complex.I) (-Complex.I) (-1) Complex.I) ∧
    (K 1 2 3 = (fun _ => rotation) → HasMissingEnd P K Complex.I (-Complex.I) (-1) Complex.I) ∧
    (K 0 1 3 = (fun _ => rotation) → HasMissingEnd P K (-Complex.I) (-1) (-1) Complex.I) := by
  have h1 : (-1 : ℂ) ≠ Complex.I := fun h => by simpa using congrArg Complex.re h
  have h2 : -Complex.I ≠ (-1 : ℂ) := fun h => by simpa using congrArg Complex.re h
  have hi : incl ∈ holomorphicTriangles 𝓘(ℝ, ℂ) (fun _ => rotation) univ univ univ (-Complex.I) (-1)
      Complex.I := by
    have hW : IsWhitneyTriangle univ univ univ (-Complex.I) (-1) Complex.I incl :=
      ⟨fun _ h => h, fun _ h => h, fun _ h => h, by simp⟩
    exact ⟨Quot.mk _ ⟨_, hW⟩, hW, rfl, isHolomorphic_incl⟩
  have hc : ∀ (k : ℂ → ∀ x : ℂ, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x) (c : ℂ),
      ContinuousMap.const _ c ∈ holomorphicTriangles 𝓘(ℝ, ℂ) k univ univ univ c c c := fun k c => by
    have hW : IsWhitneyTriangle univ univ univ c c c (ContinuousMap.const _ c) := by
      simp [IsWhitneyTriangle]
    exact ⟨Quot.mk _ ⟨_, hW⟩, hW, rfl, isHolomorphic_const _ _⟩
  exact ⟨fun h => hasMissingEnd (fun h' => h2 h'.1) (.tall _ ⟨_, h ▸ hi⟩ ⟨_, hc _ _⟩),
    fun h => hasMissingEnd (fun h' => h2 h'.2.1) (.tall _ ⟨_, hc _ _⟩ ⟨_, h ▸ hi⟩),
    fun h => hasMissingEnd (fun h' => h2 h'.2.1) (.flat _ ⟨_, h ▸ hi⟩ ⟨_, hc _ _⟩),
    fun h => hasMissingEnd (fun h' => h2 h'.1) (.flat _ ⟨_, hc _ _⟩ ⟨_, h ▸ hi⟩)⟩

end Missing

/-- Example and non-example. The folded disk is the only holomorphic rectangle, of the heights in
`S`.  An end is modelled on it and a constant triangle exactly when all large heights occur. -/
theorem exists_isRectangleEnd_fold_iff (S : Set ℝ) :
    ∃ b : BrokenRectangle 𝓘(ℝ, ℂ) 0 (fun _ _ _ => foldedDiskFamily) (foldRectangles S) foldSets
        (-2) 0 0 0,
      (∃ γ : ℝ → ↥(rectangleModuli 𝓘(ℝ, ℂ) (foldRectangles S) foldClass), IsRectangleEnd b γ) ↔
        ∃ R, Ioi R ⊆ S := by
  have hW := isWhitneyRectangle_foldedDisk one_pos
  have hf : IsWhitneyTriangle univ univ {0} (-2) 0 0 foldedDisk :=
    ⟨hW.2.1.1, hW.2.1.2.1, hW.2.1.2.2.2, fun _ _ _ => mem_univ _, fun _ _ _ _ => mem_univ _,
      fun z hz _ hi => (foldFun_of_im_nonneg hz).1 hi⟩
  have hg : IsWhitneyTriangle univ {0} {0} 0 0 0
      (ContinuousMap.const (closedBall (0 : ℂ) 1) (0 : ℂ)) := by
    simp [IsWhitneyTriangle]
  have hne : diskExtension foldedDisk (-Complex.I) ≠ diskExtension foldedDisk Complex.I := by
    rw [show diskExtension foldedDisk (-Complex.I) = -2 from
      (StripDisc.diskExtension_apply (by simp)).trans (hf.1 _ rfl),
      show diskExtension foldedDisk Complex.I = 0 from
      (StripDisc.diskExtension_apply (by simp)).trans (hf.2.2.1 _ rfl)]
    norm_num
  let b : BrokenRectangle 𝓘(ℝ, ℂ) 0 (fun _ _ _ => foldedDiskFamily) (foldRectangles S) foldSets
      (-2) 0 0 0 := .tall 0
    ⟨foldedDisk, Quot.mk _ ⟨_, hf⟩, hf, rfl, (isHolomorphic_foldedDiskFamily_iff hne).2 rfl⟩
    ⟨_, Quot.mk _ ⟨_, hg⟩, hg, rfl, isHolomorphic_const _ _⟩
  have hM := rectangleModuli_foldClass S
  have hb : ∀ p : ℕ → ↥(rectangleModuli 𝓘(ℝ, ℂ) (foldRectangles S) foldClass),
      b.IsLimit (fun n => (p n).1) ↔ Tendsto (fun n => (p n).1.1) atTop atTop := fun p => by
    refine ⟨fun h => h.1, fun h => ?_⟩
    have := breaksInto_iff.2 (isBroken_const foldedDisk h).1
    rw [hf.2.2.1 topPoint rfl] at this
    change BreaksInto (fun n => (p n).1.2) _ _ _
    simpa only [fun n => (hM.subset (p n).2).2.2] using this
  refine ⟨b, fun ⟨γ, hγ⟩ => ⟨(γ 0).1.1, fun s hs => ?_⟩, fun ⟨R, hR⟩ => ?_⟩
  · have hc : Continuous fun t => (γ t).1.1 :=
      continuous_fst.comp (continuous_subtype_val.comp hγ.1.continuous)
    have ht : Tendsto (fun t => (γ t).1.1) atTop atTop := tendsto_of_seq_tendsto fun t ht =>
      (hb _).1 ((hγ.2 _).2 ⟨t, ht, Eventually.of_forall fun _ => rfl⟩)
    obtain ⟨t, ht⟩ := (ht.eventually_ge_atTop s).exists
    obtain ⟨a, -, rfl⟩ := intermediate_value_uIcc hc.continuousOn
      (Icc_subset_uIcc ⟨le_of_lt hs, ht⟩)
    exact (hM.subset (γ a).2).1
  · set r := max R 0
    let γ : ℝ → ↥(rectangleModuli 𝓘(ℝ, ℂ) (foldRectangles S) foldClass) := fun t =>
      ⟨(r + Real.exp t, foldedDisk), hM.superset ⟨hR ((le_max_left R 0).trans_lt
        (lt_add_of_pos_right r t.exp_pos)), by positivity, rfl⟩⟩
    have hr : ∀ p : ↥(rectangleModuli 𝓘(ℝ, ℂ) (foldRectangles S) foldClass), r < p.1.1 →
        p = γ (Real.log (p.1.1 - r)) := fun p hp => Subtype.ext (Prod.ext (by
      change _ = r + _
      rw [Real.exp_log (sub_pos.2 hp), add_sub_cancel]) (hM.subset p.2).2.2)
    have hh : Continuous fun p : ↥(rectangleModuli 𝓘(ℝ, ℂ) (foldRectangles S) foldClass) => p.1.1 :=
      continuous_fst.comp continuous_subtype_val
    refine ⟨γ, ⟨.of_comp (by fun_prop) hh
      ((Homeomorph.addLeft r).isEmbedding.comp Real.isOpenEmbedding_exp.isEmbedding), ?_⟩, fun p =>
      (hb p).trans ⟨fun h => ⟨fun n => Real.log ((p n).1.1 - r), ?_, ?_⟩, fun ⟨t, ht, h⟩ => ?_⟩⟩
    · convert (isOpen_Ioi (a := r)).preimage hh using 1
      exact Subset.antisymm (range_subset_iff.2 fun t => lt_add_of_pos_right r t.exp_pos)
        fun p hp => ⟨_, (hr p hp).symm⟩
    · exact Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ (-r) h)
    · exact (h.eventually_gt_atTop r).mono fun n hn => hr _ hn
    · refine (tendsto_atTop_add_const_left _ r (Real.tendsto_exp_atTop.comp ht)).congr' ?_
      filter_upwards [h] with n hn
      rw [hn]
      rfl

end RectangleEndsSanity

end Published5

end
