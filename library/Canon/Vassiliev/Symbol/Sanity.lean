/-
Tests for `Canon.Vassiliev.Symbol`: positive resolutions, chord diagrams of singular links,
symbols of link invariants, and the modules of Vassiliev invariants.
-/
import Canon.Vassiliev.Symbol
import Canon.Knot.Standard
import Canon.Knot.LinkingNumber
import Canon.Knot.FiniteType.Sanity
import Canon.ChordDiagram.Endpoints.Sanity
import Canon.Lemmas.Vassiliev.SingularExamples
import Canon.Lemmas.Vassiliev.Cube
import Canon.Lemmas.Vassiliev.SingularValue
import Canon.Lemmas.Vassiliev.LinkingInvariant
import Canon.Lemmas.Vassiliev.SignedResolution
import Canon.Lemmas.Vassiliev.WavyLink
import Canon.Lemmas.Vassiliev.Rose
import Canon.Lemmas.Vassiliev.CurveVal
import Canon.Lemmas.Vassiliev.Bridge
import Canon.Lemmas.Vassiliev.CubeProduct
import Canon.Lemmas.Vassiliev.PositiveFace
import Canon.Lemmas.Vassiliev.OneTerm
import Canon.Lemmas.Vassiliev.OrderZero
import Canon.Lemmas.Knot.SingularCurvesLinking
import Canon.Lemmas.ChordDiagram.Code
import Canon.Lemmas.ChordDiagram.Endpoints
import Canon.Lemmas.ChordDiagram.Order
import Canon.Lemmas.Vassiliev.TrefoilUnfolding
import Canon.Lemmas.Vassiliev.Fundamental.Assembly

namespace Vassiliev

namespace Sanity

open scoped Manifold ContDiff

open Knot Knot.MarkedSingularLink ChordDiagram

/-! ### The triple product -/

/-- The standard basis of `ℝ³` has triple product `1`. -/
theorem tripleProduct_standard_basis :
    tripleProduct !₂[1, 0, 0] !₂[0, 1, 0] !₂[0, 0, 1] = 1 := by
  simp [tripleProduct, Matrix.det_fin_three]

/-- Exchanging two vectors changes the sign of the triple product. -/
theorem tripleProduct_swap (x y z : EuclideanSpace ℝ (Fin 3)) :
    tripleProduct y x z = -tripleProduct x y z := by
  simp only [tripleProduct, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val',
    Matrix.cons_val_fin_one]
  simp
  ring

/-- The triple product does not change under a cyclic permutation of the three vectors. -/
theorem tripleProduct_cyclic (x y z : EuclideanSpace ℝ (Fin 3)) :
    tripleProduct y z x = tripleProduct x y z := by
  simp only [tripleProduct, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val',
    Matrix.cons_val_fin_one]
  simp
  ring

/-- With the third vector the vertical unit vector, the triple product is the planar determinant
of the horizontal parts of the first two: the usual sign of a crossing seen from above, with the
first vector along the upper branch and the second along the lower one. -/
theorem tripleProduct_vertical (x y : EuclideanSpace ℝ (Fin 3)) :
    tripleProduct x y !₂[0, 0, 1] = x 0 * y 1 - x 1 * y 0 := by
  simp [tripleProduct, Matrix.det_fin_three]

/-- A positive crossing in the usual picture: the upper branch runs in the direction `(1, 1, 0)`,
the lower branch in the direction `(-1, 1, 0)`, and the vertical unit vector points from the
lower branch to the upper one. -/
theorem tripleProduct_positive_crossing :
    0 < tripleProduct !₂[1, 1, 0] !₂[-1, 1, 0] !₂[0, 0, 1] := by
  simp [tripleProduct, Matrix.det_fin_three]

/-- Exchanging the roles of the two branches of a crossing, with the third vector reversed
accordingly, does not change the triple product: the sign of a crossing does not depend on which
branch is named first. -/
theorem tripleProduct_swap_neg (x y z : EuclideanSpace ℝ (Fin 3)) :
    tripleProduct y x (-z) = tripleProduct x y z := by
  simp only [tripleProduct, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val',
    Matrix.cons_val_fin_one]
  simp
  ring

/-- Three vectors two of which are equal have triple product `0`. -/
theorem tripleProduct_self (x z : EuclideanSpace ℝ (Fin 3)) : tripleProduct x x z = 0 := by
  simp only [tripleProduct, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val',
    Matrix.cons_val_fin_one]
  simp
  ring

/-! ### The chord diagram of a singular link -/

section ChordDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n k : ℕ}

/-- The chord diagram of a singular link with `k` double points has `k` chords. -/
theorem order_chordDiagram (K : MarkedSingularLink I M n k) : K.chordDiagram.order = k :=
  order_ofEndpoints _

/-- The chord diagram of a link, a singular link without double points, has no chords. -/
theorem chordDiagram_of_zero (K : MarkedSingularLink I M n 0) (h : IsCode fun _ : Fin n => []) :
    K.chordDiagram = OnCircles.mk (fun _ => []) h := by
  unfold MarkedSingularLink.chordDiagram ofEndpoints
  congr 1

/-- Every singular knot with one double point has the same chord diagram: one chord on the
circle. -/
theorem chordDiagram_of_one (K : MarkedSingularLink I M 1 1) (h : IsCode (k := 1) ![[0, 0]]) :
    K.chordDiagram = OnCircles.mk ![[0, 0]] h := by
  unfold MarkedSingularLink.chordDiagram ofEndpoints
  congr 1
  funext c
  have hc : c = 0 := Subsingleton.elim _ _
  subst hc
  have hperm : (endpointWords (fun j b => ((K.branch j b).1,
      toIcoMod Real.two_pi_pos 0 (K.branch j b).2)) 0).Perm (List.replicate 2 0) := by
    unfold endpointWords
    refine ((List.perm_insertionSort _ _).map _).trans ?_
    have hall : ∀ x : Fin 1 × Bool, decide ((K.branch x.1 x.2).1 = 0) = true := by
      intro x
      simp [Subsingleton.elim (K.branch x.1 x.2).1 0]
    simp [List.finRange, hall]
  exact List.perm_replicate.1 hperm

/-- A singular link with two components and one double point that lies on both components has
the chord diagram with one chord joining the two circles. -/
theorem chordDiagram_of_mixed (K : MarkedSingularLink I M 2 1) (h1 : (K.branch 0 true).1 = 0)
    (h2 : (K.branch 0 false).1 = 1) (h : IsCode (k := 2) ![[0], [0]]) :
    K.chordDiagram = OnCircles.mk ![[0], [0]] h := by
  unfold MarkedSingularLink.chordDiagram ofEndpoints
  congr 1
  funext c
  fin_cases c <;> simp [endpointWords, List.finRange, h1, h2]

/-- The chord diagram does not depend on the real parameters chosen for the preimages of the
double points: two singular links whose preimages are the same points of the circles, with
parameters that differ by multiples of `2π`, have the same chord diagram. -/
theorem chordDiagram_eq_of_sameParam (K K' : MarkedSingularLink I M n k)
    (h : ∀ j b, SameParam (K.branch j b) (K'.branch j b)) :
    K.chordDiagram = K'.chordDiagram := by
  unfold MarkedSingularLink.chordDiagram
  congr 1
  funext j b
  obtain ⟨h1, m, hm⟩ := h j b
  refine Prod.ext h1 ?_
  have h2 : (K.branch j b).2 = (K'.branch j b).2 + m • (2 * Real.pi) := by
    rw [zsmul_eq_mul]
    linarith
  show toIcoMod Real.two_pi_pos 0 (K.branch j b).2 = toIcoMod Real.two_pi_pos 0 (K'.branch j b).2
  rw [h2, toIcoMod_add_zsmul]

/-- The chord diagram does not depend on the numbering of the double points nor on the order of
the two preimages of a double point: renumbering the double points by a permutation `σ` and
exchanging the two preimages of the double points `j` with `s j` true gives the same chord
diagram. -/
theorem chordDiagram_eq_of_relabel (K K' : MarkedSingularLink I M n k) (σ : Equiv.Perm (Fin k))
    (s : Fin k → Bool) (h : ∀ j b, K'.branch j b = K.branch (σ j) (xor b (s j))) :
    K'.chordDiagram = K.chordDiagram := by
  unfold MarkedSingularLink.chordDiagram
  have hinj : ∀ j c j' c',
      ((K.branch j c).1, toIcoMod Real.two_pi_pos 0 (K.branch j c).2) =
        ((K.branch j' c').1, toIcoMod Real.two_pi_pos 0 (K.branch j' c').2) →
      j = j' ∧ c = c' := fun j c j' c' he =>
    K.branch_injective j c j' c'
      ⟨(Prod.ext_iff.1 he).1, (samePt_iff_toIcoMod_eq 0 _ _).2 (Prod.ext_iff.1 he).2⟩
  rw [← EndpointsSanity.ofEndpoints_relabel _ hinj σ s]
  congr 1
  funext j b
  rw [h, Bool.xor_comm]

/-- The chord diagram is that of the singular link: it does not depend on the marking chosen,
two marked singular links with the same curves have the same chord diagram. -/
theorem chordDiagram_eq_of_curves_eq (K K' : MarkedSingularLink I M n k)
    (h : ∀ i t, K' i t = K i t) : K'.chordDiagram = K.chordDiagram := by
  obtain ⟨σ, s, hbr⟩ := K.exists_perm_sameParam_branch K' h
  unfold MarkedSingularLink.chordDiagram
  have hinj : ∀ j c j' c',
      ((K.branch j c).1, toIcoMod Real.two_pi_pos 0 (K.branch j c).2) =
        ((K.branch j' c').1, toIcoMod Real.two_pi_pos 0 (K.branch j' c').2) →
      j = j' ∧ c = c' := fun j c j' c' he =>
    K.branch_injective j c j' c'
      ⟨(Prod.ext_iff.1 he).1, (samePt_iff_toIcoMod_eq 0 _ _).2 (Prod.ext_iff.1 he).2⟩
  rw [← EndpointsSanity.ofEndpoints_relabel _ hinj σ s]
  congr 1
  funext j b
  rw [Bool.xor_comm (s j) b]
  exact Prod.ext (hbr j b).1 ((samePt_iff_toIcoMod_eq 0 _ _).1 (hbr j b).2)

/-- The chord diagram does not depend on the base points of the circles: moving the origin of
the parameter of the `i`-th circle by `c i`, so that the preimages of the double points on it get
the parameters `t - c i`, gives the same chord diagram. -/
theorem chordDiagram_eq_of_shift (K K' : MarkedSingularLink I M n k) (c : Fin n → ℝ)
    (h : ∀ j b, K'.branch j b = ((K.branch j b).1, (K.branch j b).2 - c (K.branch j b).1)) :
    K'.chordDiagram = K.chordDiagram := by
  unfold MarkedSingularLink.chordDiagram
  have h1 := EndpointsSanity.ofEndpoints_toIcoMod Real.two_pi_pos (fun j b => K.branch j b) c
  have h2 := EndpointsSanity.ofEndpoints_strictMono
    (fun j b => ((K.branch j b).1,
      toIcoMod Real.two_pi_pos (c (K.branch j b).1) (K.branch j b).2))
    (fun i x => x - c i) fun i x y hxy => sub_lt_sub_right hxy _
  rw [← h1, ← h2]
  congr 1
  funext j b
  rw [h]
  refine Prod.ext rfl ?_
  show toIcoMod Real.two_pi_pos 0 ((K.branch j b).2 - c (K.branch j b).1) =
    toIcoMod Real.two_pi_pos (c (K.branch j b).1) (K.branch j b).2 - c (K.branch j b).1
  rw [toIcoMod_sub_eq_sub, zero_add]

/-- A singular link with two components and one double point that lies twice on one component
does not have the chord diagram with one chord joining the two circles. -/
theorem chordDiagram_ne_of_not_mixed (K : MarkedSingularLink I M 2 1)
    (h1 : (K.branch 0 true).1 = (K.branch 0 false).1) (h : IsCode (k := 2) ![[0], [0]]) :
    K.chordDiagram ≠ OnCircles.mk ![[0], [0]] h := by
  intro hK
  unfold MarkedSingularLink.chordDiagram ofEndpoints at hK
  obtain ⟨r, f, -, hw⟩ := (OnCircles.mk_eq_mk_iff _ _).1 hK
  have h0 := congrArg List.length (hw 0)
  have h1' := congrArg List.length (hw 1)
  simp only [endpointWords, List.length_map, List.length_insertionSort] at h0 h1'
  have hc : (K.branch 0 false).1 = 0 ∨ (K.branch 0 false).1 = 1 := by
    generalize (K.branch 0 false).1 = c
    fin_cases c <;> simp
  rcases hc with hc | hc
  · simp [List.finRange, h1, hc] at h1'
  · simp [List.finRange, h1, hc] at h0

/-- Two double points of a singular knot whose preimages alternate along the circle, in the order
`a < b < c < d` with `a`, `c` mapped to the first double point and `b`, `d` to the second, give
the chord diagram with two chords that cross. -/
theorem chordDiagram_cross (K : MarkedSingularLink I M 1 2) {a b c d : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hd : d < 2 * Real.pi) (h1 : (K.branch 0 false).2 = a)
    (h2 : (K.branch 1 false).2 = b) (h3 : (K.branch 0 true).2 = c)
    (h4 : (K.branch 1 true).2 = d) (h : IsCode (k := 1) ![[0, 1, 0, 1]]) :
    K.chordDiagram = OnCircles.mk ![[0, 1, 0, 1]] h := by
  have hI : ∀ x : ℝ, 0 ≤ x → x < 2 * Real.pi → toIcoMod Real.two_pi_pos 0 x = x :=
    fun x h0 h1 => (toIcoMod_eq_self Real.two_pi_pos).2 ⟨h0, by simpa using h1⟩
  unfold MarkedSingularLink.chordDiagram ofEndpoints
  congr 1
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  rw [endpointWords_eq_map_of_pairwise_lt _ 0
    (l := [(0, false), (1, false), (0, true), (1, true)])]
  · rfl
  · rintro ⟨j, s⟩
    refine ⟨fun _ => Subsingleton.elim _ _, fun _ => ?_⟩
    fin_cases j <;> cases s <;> simp
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true, h1, h2, h3, h4]
    rw [hI a ha (by linarith), hI b (by linarith) (by linarith), hI c (by linarith) (by linarith),
      hI d (by linarith) hd]
    refine ⟨⟨hab, ?_, ?_⟩, ⟨hbc, ?_⟩, hcd⟩ <;> linarith

/-- Two double points of a singular knot whose preimages do not alternate along the circle, in
the order `a < b < c < d` with `a`, `b` mapped to the first double point and `c`, `d` to the
second, give the chord diagram with two parallel chords. -/
theorem chordDiagram_parallel (K : MarkedSingularLink I M 1 2) {a b c d : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < 2 * Real.pi)
    (h1 : (K.branch 0 false).2 = a) (h2 : (K.branch 0 true).2 = b)
    (h3 : (K.branch 1 false).2 = c) (h4 : (K.branch 1 true).2 = d)
    (h : IsCode (k := 1) ![[0, 0, 1, 1]]) :
    K.chordDiagram = OnCircles.mk ![[0, 0, 1, 1]] h := by
  have hI : ∀ x : ℝ, 0 ≤ x → x < 2 * Real.pi → toIcoMod Real.two_pi_pos 0 x = x :=
    fun x h0 h1 => (toIcoMod_eq_self Real.two_pi_pos).2 ⟨h0, by simpa using h1⟩
  unfold MarkedSingularLink.chordDiagram ofEndpoints
  congr 1
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  rw [endpointWords_eq_map_of_pairwise_lt _ 0
    (l := [(0, false), (0, true), (1, false), (1, true)])]
  · rfl
  · rintro ⟨j, s⟩
    refine ⟨fun _ => Subsingleton.elim _ _, fun _ => ?_⟩
    fin_cases j <;> cases s <;> simp
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true, h1, h2, h3, h4]
    rw [hI a ha (by linarith), hI b (by linarith) (by linarith), hI c (by linarith) (by linarith),
      hI d (by linarith) hd]
    refine ⟨⟨hab, ?_, ?_⟩, ⟨hbc, ?_⟩, hcd⟩ <;> linarith

/-- The direction of the circle is seen. Four double points of a singular knot whose eight
preimages `a 0 < a 1 < … < a 7` are paired in the pattern `0, 0, 1, 2, 3, 1, 3, 2` (the first
double point is the image of `a 0` and `a 1`, the second of `a 2` and `a 5`, the third of `a 3`
and `a 7`, the fourth of `a 4` and `a 6`) give the chord diagram with that code, the circle being
read in the direction of the increasing parameter. This diagram is not its own mirror image. -/
theorem chordDiagram_chiral (K : MarkedSingularLink I M 1 4) {a : Fin 8 → ℝ} (ha : StrictMono a)
    (h0 : 0 ≤ a 0) (h7 : a 7 < 2 * Real.pi)
    (hK : ∀ j, (K.branch j false).2 = a (![0, 2, 3, 4] j) ∧
      (K.branch j true).2 = a (![1, 5, 7, 6] j))
    (h : IsCode (k := 1) ![[0, 0, 1, 2, 3, 1, 3, 2]]) :
    K.chordDiagram = OnCircles.mk ![[0, 0, 1, 2, 3, 1, 3, 2]] h := by
  have hI : ∀ i, toIcoMod Real.two_pi_pos 0 (a i) = a i := fun i =>
    (toIcoMod_eq_self Real.two_pi_pos).2 ⟨h0.trans (ha.monotone (Fin.zero_le i)),
      by simpa using (ha.monotone (Fin.le_last i)).trans_lt h7⟩
  unfold MarkedSingularLink.chordDiagram ofEndpoints
  congr 1
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  rw [endpointWords_eq_map_of_pairwise_lt _ 0
    (l := [(0, false), (0, true), (1, false), (2, false), (3, false), (1, true), (3, true),
      (2, true)])]
  · rfl
  · rintro ⟨j, s⟩
    refine ⟨fun _ => Subsingleton.elim _ _, fun _ => ?_⟩
    fin_cases j <;> cases s <;> simp
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true, (hK _).1,
      (hK _).2, hI]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> exact ha (by decide)

/-- Running the circle in the opposite direction changes the chord diagram. Let `K` be a singular
knot as in `chordDiagram_chiral`, with `0 < a 0`, and let `K'` have its double points at the
parameters `2π - t` for the preimages `t` of the double points of `K`, as the knot `K` run
backwards has. Then the chord diagram of `K'` is the mirror image `2, 3, 1, 3, 2, 1, 0, 0` of
the chord diagram of `K`, and the two diagrams are different. -/
theorem chordDiagram_ne_of_reversed (K K' : MarkedSingularLink I M 1 4) {a : Fin 8 → ℝ}
    (ha : StrictMono a) (h0 : 0 < a 0) (h7 : a 7 < 2 * Real.pi)
    (hK : ∀ j, (K.branch j false).2 = a (![0, 2, 3, 4] j) ∧
      (K.branch j true).2 = a (![1, 5, 7, 6] j))
    (hK' : ∀ j b, (K'.branch j b).2 = 2 * Real.pi - (K.branch j b).2)
    (h : IsCode (k := 1) ![[2, 3, 1, 3, 2, 1, 0, 0]]) :
    K'.chordDiagram = OnCircles.mk ![[2, 3, 1, 3, 2, 1, 0, 0]] h ∧
      K'.chordDiagram ≠ K.chordDiagram := by
  have hI : ∀ i, toIcoMod Real.two_pi_pos 0 (2 * Real.pi - a i) = 2 * Real.pi - a i := fun i =>
    (toIcoMod_eq_self Real.two_pi_pos).2
      ⟨by linarith [(ha.monotone (Fin.le_last i)).trans_lt h7],
        by simpa using h0.trans_le (ha.monotone (Fin.zero_le i))⟩
  have key : K'.chordDiagram = OnCircles.mk ![[2, 3, 1, 3, 2, 1, 0, 0]] h := by
    unfold MarkedSingularLink.chordDiagram ofEndpoints
    congr 1
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    rw [endpointWords_eq_map_of_pairwise_lt _ 0
      (l := [(2, true), (3, true), (1, true), (3, false), (2, false), (1, false), (0, true),
        (0, false)])]
    · rfl
    · rintro ⟨j, s⟩
      refine ⟨fun _ => Subsingleton.elim _ _, fun _ => ?_⟩
      fin_cases j <;> cases s <;> simp
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true, hK', (hK _).1,
        (hK _).2, hI]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_lt_sub_iff_left]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
        ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> exact ha (by decide)
  have hne : OnCircles.mk (k := 1) ![[2, 3, 1, 3, 2, 1, 0, 0]] (by decide) ≠
      OnCircles.mk ![[0, 0, 1, 2, 3, 1, 3, 2]] (by decide) := by decide
  refine ⟨key, ?_⟩
  rw [key, chordDiagram_chiral K ha h0.le h7 hK (by decide)]
  exact hne

/-- Two chords that cross and two parallel chords. Two singular knots with two double points and
the same four preimages `a < b < c < d`, paired as `a, c` and `b, d` in `K` and as `a, b` and
`c, d` in `K'`, have different chord diagrams. -/
theorem chordDiagram_cross_ne_parallel (K K' : MarkedSingularLink I M 1 2) {a b c d : ℝ}
    (ha : 0 ≤ a)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < 2 * Real.pi)
    (h1 : (K.branch 0 false).2 = a) (h2 : (K.branch 1 false).2 = b)
    (h3 : (K.branch 0 true).2 = c) (h4 : (K.branch 1 true).2 = d)
    (h1' : (K'.branch 0 false).2 = a) (h2' : (K'.branch 0 true).2 = b)
    (h3' : (K'.branch 1 false).2 = c) (h4' : (K'.branch 1 true).2 = d) :
    K.chordDiagram ≠ K'.chordDiagram := by
  rw [chordDiagram_cross K ha hab hbc hcd hd h1 h2 h3 h4 (by decide),
    chordDiagram_parallel K' ha hab hbc hcd hd h1' h2' h3' h4' (by decide)]
  decide

end ChordDiagram

/-- Singular knots with prescribed preimages of their double points exist: for `2k` different
points `a j`, `b j` of `[0, 2π)` there is a singular knot in `ℝ³` with `k` double points whose
`j`-th double point is the image of the parameters `a j` and `b j`. -/
theorem exists_singularLink_branch_eq {k : ℕ} (a b : Fin k → ℝ)
    (ha : ∀ j, 0 ≤ a j ∧ a j < 2 * Real.pi) (hb : ∀ j, 0 ≤ b j ∧ b j < 2 * Real.pi)
    (haa : ∀ j j', a j = a j' → j = j') (hbb : ∀ j j', b j = b j' → j = j')
    (hab : ∀ j j', a j ≠ b j') :
    ∃ K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k,
      ∀ j, K.branch j true = (0, a j) ∧ K.branch j false = (0, b j) := by
  have key : ∀ x y : ℝ, 0 ≤ x ∧ x < 2 * Real.pi → 0 ≤ y ∧ y < 2 * Real.pi → SamePt x y →
      x = y := by
    intro x y hx hy h
    refine h.eq_of_abs_sub_lt ?_
    rw [abs_lt]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hP : IsChordParams a b :=
    ⟨fun j j' h => haa j j' (key _ _ (ha j) (ha j') h),
      fun j j' h => hbb j j' (key _ _ (hb j) (hb j') h),
      fun j j' h => hab j j' (key _ _ (ha j) (hb j') h)⟩
  obtain ⟨κ, hκ⟩ := exists_isSingCurve hP
  exact ⟨hκ.singularLink hP, fun j => ⟨rfl, rfl⟩⟩

/-- Every chord diagram on the circle is the chord diagram of a singular knot in `ℝ³`. -/
theorem exists_chordDiagram_eq (D : OnCircles 1) :
    ∃ (k : ℕ) (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) 1 k),
      K.chordDiagram = D := by
  obtain ⟨m, a, b, ha, hb, haa, hbb, hab, hD⟩ := exists_ofEndpoints_eq_circle D
  obtain ⟨K, hK⟩ := exists_singularLink_branch_eq a b (fun j => ⟨(ha j).1, (ha j).2⟩)
    (fun j => ⟨(hb j).1, (hb j).2⟩) haa hbb hab
  refine ⟨m, K, ?_⟩
  rw [← hD]
  unfold MarkedSingularLink.chordDiagram
  congr 1
  funext j c
  cases c
  · rw [(hK j).2]
    exact Prod.ext rfl ((toIcoMod_eq_self Real.two_pi_pos).2 ⟨(hb j).1, by simpa using (hb j).2⟩)
  · rw [(hK j).1]
    exact Prod.ext rfl ((toIcoMod_eq_self Real.two_pi_pos).2 ⟨(ha j).1, by simpa using (ha j).2⟩)

/-- A singular knot in `ℝ³` whose chord diagram is not its own mirror image, and the direction of
the circle. There are singular knots `K` and `K'` in `ℝ³` with four double points such that the
double points of `K` are the images of the parameters `1/2` and `1`, `3/2` and `3`, `2` and `4`,
`5/2` and `7/2`, those of `K'` are the images of the parameters `2π - t` for these `t`, the chord
diagram of `K` has the code `0, 0, 1, 2, 3, 1, 3, 2`, the chord diagram of `K'` has the mirror
code `2, 3, 1, 3, 2, 1, 0, 0`, and the two chord diagrams are different. -/
theorem exists_chordDiagram_ne_reversed :
    ∃ K K' : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 4,
      (∀ j, K.branch j false = (0, ![1 / 2, 3 / 2, 2, 5 / 2] j) ∧
        K.branch j true = (0, ![1, 3, 4, 7 / 2] j)) ∧
      (∀ j b, K'.branch j b = (0, 2 * Real.pi - (K.branch j b).2)) ∧
      K.chordDiagram = OnCircles.mk ![[0, 0, 1, 2, 3, 1, 3, 2]] (by decide) ∧
      K'.chordDiagram = OnCircles.mk ![[2, 3, 1, 3, 2, 1, 0, 0]] (by decide) ∧
      K'.chordDiagram ≠ K.chordDiagram := by
  have hpi := Real.pi_gt_three
  obtain ⟨K, hK⟩ := exists_singularLink_branch_eq ![1, 3, 4, 7 / 2] ![1 / 2, 3 / 2, 2, 5 / 2]
    (fun j => by fin_cases j <;> constructor <;> norm_num <;> linarith)
    (fun j => by fin_cases j <;> constructor <;> norm_num <;> linarith)
    (fun j j' h => by fin_cases j <;> fin_cases j' <;> first | rfl | (norm_num at h))
    (fun j j' h => by fin_cases j <;> fin_cases j' <;> first | rfl | (norm_num at h))
    (fun j j' => by fin_cases j <;> fin_cases j' <;> norm_num)
  obtain ⟨K', hK'⟩ := exists_singularLink_branch_eq
    (fun j => 2 * Real.pi - ![1, 3, 4, 7 / 2] j)
    (fun j => 2 * Real.pi - ![1 / 2, 3 / 2, 2, 5 / 2] j)
    (fun j => by fin_cases j <;> constructor <;> norm_num <;> linarith)
    (fun j => by fin_cases j <;> constructor <;> norm_num <;> linarith)
    (fun j j' h => by
      fin_cases j <;> fin_cases j' <;> first | rfl | (exfalso; norm_num at h))
    (fun j j' h => by
      fin_cases j <;> fin_cases j' <;> first | rfl | (exfalso; norm_num at h))
    (fun j j' => by fin_cases j <;> fin_cases j' <;> norm_num)
  have hb : ∀ j b, K'.branch j b = (0, 2 * Real.pi - (K.branch j b).2) := by
    intro j b
    cases b
    · rw [(hK' j).2, (hK j).2]
    · rw [(hK' j).1, (hK j).1]
  have ha : StrictMono fun i : Fin 8 => (((i : ℕ) : ℝ) + 1) / 2 := by
    intro i i' h
    have : ((i : ℕ) : ℝ) < ((i' : ℕ) : ℝ) := by exact_mod_cast h
    simp only
    linarith
  have hKa : ∀ j, (K.branch j false).2 = (((![0, 2, 3, 4] j : Fin 8) : ℕ) + 1 : ℝ) / 2 ∧
      (K.branch j true).2 = (((![1, 5, 7, 6] j : Fin 8) : ℕ) + 1 : ℝ) / 2 := by
    intro j
    rw [(hK j).1, (hK j).2]
    fin_cases j <;> constructor <;> norm_num
  have h1 := chordDiagram_chiral K ha (by norm_num) (by norm_num; linarith) hKa (by decide)
  have h2 := chordDiagram_ne_of_reversed K K' ha (by norm_num) (by norm_num; linarith) hKa
    (fun j b => by rw [hb j b]) (by decide)
  exact ⟨K, K', fun j => ⟨(hK j).2, (hK j).1⟩, hb, h1, h2.1, h2.2⟩

/-! ### Positive resolutions -/

/-- A positive resolution is a complete resolution. -/
theorem isUnsignedResolution_of_isPositiveResolution {n k : ℕ}
    {K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n k}
    {T : (Fin k → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : K.IsPositiveResolution T) : K.IsUnsignedResolution T := by
  obtain ⟨F, hF, -, hT⟩ := h
  exact ⟨F, hF, hT⟩

/-- A positive resolution consists of the corners `(± 1, …, ± 1)` of a positive unfolding, in
the form with ordinary derivatives: on each wall `u j = 0` the velocity of the first branch
through the `j`-th double point, that of the second branch and the velocity at which the first
moves away from the second have positive determinant. -/
theorem isPositiveResolution_iff_isPositiveUnfolding {n k : ℕ}
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n k)
    (T : (Fin k → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    K.IsPositiveResolution T ↔
      ∃ F : (Fin k → ℝ) → Fin n → ℝ → EuclideanSpace ℝ (Fin 3),
        Link.Sanity.IsPositiveUnfolding K F ∧
          ∀ ε i t, T ε i t = F (fun j => if ε j then 1 else -1) i t := by
  constructor
  · rintro ⟨F, hF, hpos, hT⟩
    refine ⟨F, ⟨hF, fun u j hu => ?_⟩, hT⟩
    have h := hpos u j hu
    simp only [velocity_eq_deriv] at h
    exact h
  · rintro ⟨F, ⟨hF, hpos⟩, hT⟩
    refine ⟨F, hF, fun u j hu => ?_, hT⟩
    simp only [velocity_eq_deriv]
    exact hpos u j hu

/-- A link, as a singular link without double points, has exactly one positive resolution:
itself. -/
theorem isPositiveResolution_zero_iff {n : ℕ}
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n 0)
    (T : (Fin 0 → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    K.IsPositiveResolution T ↔ ∀ ε i t, T ε i t = K i t := by
  constructor
  · intro h ε i t
    rw [(isUnsignedResolution_iff_of_zero K T).1 (isUnsignedResolution_of_isPositiveResolution h) ε]
    rfl
  · intro h
    obtain ⟨F, hF, hT⟩ := (isUnsignedResolution_iff_of_zero K T).2 fun ε => Link.ext fun i t => h ε i t
    exact ⟨F, hF, fun _ j => j.elim0, hT⟩

/-- The figure-eight curve `t ↦ (cos t, sin 2t, 0)` is a singular knot with one double point,
the origin, reached at the parameters `π/2` and `3π/2`; its chord diagram is the circle with one
chord. The curves `t ↦ (cos t, sin 2t, sin t)`, named `true`, and `t ↦ (cos t, sin 2t, -sin t)`,
named `false`, form a positive resolution of it: in the first one the branch through `π/2`, with
velocity `(-1, -2, 0)`, passes at height `1` above the branch through `3π/2`, with velocity
`(1, -2, 0)`, and `(-1) * (-2) - (-2) * 1 > 0`. -/
theorem exists_isPositiveResolution_figureEight :
    ∃ (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 1)
      (T : (Fin 1 → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
      (∀ t, K 0 t = !₂[Real.cos t, Real.sin (2 * t), 0]) ∧
      K.branch 0 true = (0, Real.pi / 2) ∧ K.branch 0 false = (0, 3 * Real.pi / 2) ∧
      K.chordDiagram = OnCircles.mk ![[0, 0]] (by decide) ∧
      K.IsPositiveResolution T ∧
      (∀ t, T (fun _ => true) 0 t = !₂[Real.cos t, Real.sin (2 * t), Real.sin t]) ∧
      ∀ t, T (fun _ => false) 0 t = !₂[Real.cos t, Real.sin (2 * t), -Real.sin t] := by
  refine ⟨figureEightKnot, figureEightResolution, fun t => ?_, rfl, rfl,
    chordDiagram_of_one _ _,
    ⟨figureEightFamily, isUnfolding_figureEightFamily, fun u j _ => ?_, fun _ _ _ => rfl⟩,
    fun t => ?_, fun t => ?_⟩
  · show figureEight 0 t = _
    simp [figureEight]
  · rw [figureEightKnot_branch, velocity_figureEightFamily_true, velocity_figureEightFamily_false,
      velocity_figureEightFamily_sub]
    simp [tripleProduct, Matrix.det_fin_three]
  · show figureEight (if (fun _ : Fin 1 => true) 0 then 1 else -1) t = _
    simp [figureEight]
  · show figureEight (if (fun _ : Fin 1 => false) 0 then 1 else -1) t = _
    simp [figureEight]

/-- Pushing a circle through another one. The circles `t ↦ (cos t, sin t, 0)` and
`t ↦ (2 + cos t, 0, sin t)` meet in the point `(1, 0, 0)`, at the parameter `0` of the first and
`π` of the second: a singular link whose chord diagram is the chord joining two circles. The
pair of circles with the second one moved away to the centre `(3, 0, 0)`, named `true`, and the
pair with the second one moved to the centre `(1, 0, 0)`, named `false`, form a positive
resolution of it. The Gauss integral of the first pair is `0`, that of the second pair, the Hopf
link, is `-4π`: the linking numbers are `0` and `-1`. -/
theorem exists_isPositiveResolution_crossingCircles :
    ∃ (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 1)
      (T : (Fin 1 → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2),
      (∀ i t, K i t = if i = 0 then !₂[Real.cos t, Real.sin t, 0]
        else !₂[2 + Real.cos t, 0, Real.sin t]) ∧
      K.branch 0 true = (0, 0) ∧ K.branch 0 false = (1, Real.pi) ∧
      K.chordDiagram = OnCircles.mk ![[0], [0]] (by decide) ∧
      K.IsPositiveResolution T ∧
      (∀ ε i t, T ε i t = if i = 0 then !₂[Real.cos t, Real.sin t, 0]
        else !₂[(if ε 0 then 3 else 1) + Real.cos t, 0, Real.sin t]) ∧
      ∀ ε, MarkedSingularLink.Sanity.gaussIntegral (T ε 0) (T ε 1) =
        if ε 0 then 0 else -(4 * Real.pi) := by
  refine ⟨crossingCircles, crossingResolution, fun i t => crossingFamily_at_zero i t, rfl, rfl,
    chordDiagram_of_mixed _ rfl rfl _,
    ⟨crossingFamilyPi, isUnfolding_crossingFamily, fun u j hu => ?_, fun _ _ _ => rfl⟩,
    fun ε i t => crossingFamily_at_corner (ε 0) i t, fun ε => ?_⟩
  · rw [crossingCircles_branch, velocity_crossingFamilyPi_true, velocity_crossingFamilyPi_false,
      velocity_crossingFamilyPi_sub u j hu]
    simp [tripleProduct, Matrix.det_fin_three]
  · rw [MarkedSingularLink.Sanity.gaussIntegral_eq_linkingIntegral]
    show linkingIntegral (crossingFamily (if ε 0 then 1 else -1) 0)
      (crossingFamily (if ε 0 then 1 else -1) 1) = _
    cases ε 0
    · simpa using linkingIntegral_crossingFamily_neg_one_eq
    · simpa using linkingIntegral_crossingFamily_one

/-- The sign of a positive resolution, measured by the Gauss integral
`∬ det (c₁'(s), c₂'(t), c₁(s) - c₂(t)) / |c₁(s) - c₂(t)|³ ds dt` of two closed curves, which is
`4π` times their linking number: let a singular link have one double point, where two different
components meet. Then in every positive resolution the Gauss integral of these two components in
the link named `true` exceeds that in the link named `false` by exactly `4π`. -/
theorem gaussIntegral_sub_of_isPositiveResolution {n : ℕ}
    {K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n 1}
    (hK : (K.branch 0 true).1 ≠ (K.branch 0 false).1)
    {T : (Fin 1 → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hT : K.IsPositiveResolution T) :
    MarkedSingularLink.Sanity.gaussIntegral (T (fun _ => true) (K.branch 0 true).1)
        (T (fun _ => true) (K.branch 0 false).1) -
      MarkedSingularLink.Sanity.gaussIntegral (T (fun _ => false) (K.branch 0 true).1)
        (T (fun _ => false) (K.branch 0 false).1) = 4 * Real.pi := by
  obtain ⟨F, hF, hpos, hT⟩ := hT
  have e1 : ∀ l, (T (fun _ => true) l : ℝ → EuclideanSpace ℝ (Fin 3)) = F (fun _ => 1) l :=
    fun l => funext fun t => by rw [hT]; simp
  have e2 : ∀ l, (T (fun _ => false) l : ℝ → EuclideanSpace ℝ (Fin 3)) = F (fun _ => -1) l :=
    fun l => funext fun t => by rw [hT]; simp
  have h := hF.linkingIntegral_sub_of_mixed hK true rfl rfl
  rw [Real.sign_of_pos (hpos 0 0 rfl), mul_one] at h
  rw [MarkedSingularLink.Sanity.gaussIntegral_eq_linkingIntegral,
    MarkedSingularLink.Sanity.gaussIntegral_eq_linkingIntegral, e1, e1, e2, e2]
  exact h

/-- The sign of a positive resolution, measured by the linking number: let a singular link have
one double point, where two different components meet. Then in every positive resolution the
linking number of these two components in the link named `true` exceeds that in the link named
`false` by one, as the usual signs of crossings demand. -/
theorem linkingNumber_sub_of_isPositiveResolution {n : ℕ}
    {K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n 1}
    (hK : (K.branch 0 true).1 ≠ (K.branch 0 false).1)
    {T : (Fin 1 → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hT : K.IsPositiveResolution T) :
    (T fun _ => true).linkingNumber (K.branch 0 true).1 (K.branch 0 false).1 -
      (T fun _ => false).linkingNumber (K.branch 0 true).1 (K.branch 0 false).1 = 1 := by
  obtain ⟨F, hF, hpos, hT⟩ := hT
  exact hF.linkingNumber_sub_of_mixed (hpos 0 0 rfl) hT hK true rfl rfl

/-- A resolution that is not positive: exchanging the two names in a positive resolution of a
singular link with one double point, where two different components meet, gives a complete
resolution that is not positive. -/
theorem not_isPositiveResolution_exchange {n : ℕ}
    {K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n 1}
    (hK : (K.branch 0 true).1 ≠ (K.branch 0 false).1)
    {T : (Fin 1 → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hT : K.IsPositiveResolution T) :
    K.IsUnsignedResolution (fun ε => T fun j => !ε j) ∧
      ¬ K.IsPositiveResolution fun ε => T fun j => !ε j := by
  have hflip : (fun ε : Fin 1 → Bool => T fun j => !ε j) = fun ε => T (Cube.flip 0 ε) := by
    funext ε
    congr 1
    funext j
    rw [Subsingleton.elim j 0]
    simp [Cube.flip]
  refine ⟨?_, fun h => ?_⟩
  · rw [hflip]
    exact (isUnsignedResolution_of_isPositiveResolution hT).flip 0
  · have h1 := linkingNumber_sub_of_isPositiveResolution hK hT
    have h2 := linkingNumber_sub_of_isPositiveResolution hK h
    simp only [Bool.not_true, Bool.not_false] at h2
    omega

/-- The sign of a resolution does not depend on the order of the two preimages of a double
point: if `K'` is the singular link `K` with the two preimages of the double points `j` with
`s j` true exchanged, then `K'` and `K` have the same positive resolutions. -/
theorem isPositiveResolution_iff_of_branch_xor {n k : ℕ}
    (K K' : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n k)
    (hK : ∀ i t, K' i t = K i t) (s : Fin k → Bool)
    (hbr : ∀ j b, K'.branch j b = K.branch j (xor b (s j)))
    (T : (Fin k → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    K'.IsPositiveResolution T ↔ K.IsPositiveResolution T := by
  have key : ∀ K K' : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3)) n k,
      (∀ i t, K' i t = K i t) → (∀ j b, K'.branch j b = K.branch j (xor b (s j))) →
      K.IsPositiveResolution T → K'.IsPositiveResolution T := by
    rintro K K' hK hbr ⟨F, hF, hpos, hT⟩
    have hswap : ∀ a b c : EuclideanSpace ℝ (Fin 3), LinearIndependent ℝ ![a, b, c] →
        LinearIndependent ℝ ![b, a, -c] := by
      intro a b c h
      have h2 := h.comp (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (0 : Fin 3) 1).injective
      have e : ![a, b, c] ∘ (Equiv.swap (0 : Fin 3) 1) = ![b, a, c] := by
        funext i
        fin_cases i <;> simp [Equiv.swap_apply_def]
      rw [e] at h2
      exact linearIndependent_neg_third h2
    refine ⟨F, ⟨hF.1, fun i t => (hF.2.1 i t).trans (hK i t).symm, hF.2.2.1, fun u p q => ?_,
      fun u j hu => ?_⟩, fun u j hu => ?_, hT⟩
    · rw [hF.eq_iff u p q]
      refine or_congr Iff.rfl ⟨?_, ?_⟩
      · rintro ⟨j, b, hu, h1, h2⟩
        refine ⟨j, xor b (s j), hu, ?_, ?_⟩
        · rw [hbr]
          simpa using h1
        · rw [hbr]
          simpa using h2
      · rintro ⟨j, b, hu, h1, h2⟩
        rw [hbr] at h1 h2
        exact ⟨j, xor b (s j), hu, h1, by simpa using h2⟩
    · have h := hF.linearIndependent u j hu
      cases hs : s j
      · simpa [hbr, hs] using h
      · simp only [hbr, hs, Bool.xor_true, Bool.not_true, Bool.not_false]
        rw [← neg_sub]
        exact hswap _ _ _ h
    · have h := hpos u j hu
      cases hs : s j
      · simpa [hbr, hs] using h
      · simp only [hbr, hs, Bool.xor_true, Bool.not_true, Bool.not_false]
        rw [← neg_sub, tripleProduct_swap_neg]
        exact h
  refine ⟨key K' K (fun i t => (hK i t).symm) (fun j b => ?_), key K K' hK hbr⟩
  rw [hbr]
  simp

/-- Positive resolutions are those of the singular link: another marking of the same curves has
the same positive resolutions, with the double points renumbered. -/
theorem exists_isPositiveResolution_of_curves_eq {n k : ℕ}
    {K K' : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n k}
    (h : ∀ i t, K' i t = K i t)
    {T : (Fin k → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hT : K.IsPositiveResolution T) :
    ∃ σ : Equiv.Perm (Fin k), K'.IsPositiveResolution fun ε => T fun l => ε (σ l) := by
  obtain ⟨F, hF, hpos, hT⟩ := hT
  obtain ⟨σ, s, hbr⟩ := K.exists_perm_sameParam_branch K' h
  refine ⟨σ.symm, _, hF.of_sameParam_branch h hbr, fun w j hj => ?_, fun ε i t => hT _ i t⟩
  have hpt : ∀ b, (fun x => F (fun l => Function.update w j x (σ.symm l)) (K'.branch j b).1
        (K'.branch j b).2) =
      fun x => F (Function.update (fun l => w (σ.symm l)) (σ j) x)
        (K.branch (σ j) (xor b (s j))).1 (K.branch (σ j) (xor b (s j))).2 := by
    intro b
    funext x
    have hu : (fun l => Function.update w j x (σ.symm l)) =
        Function.update (fun l => w (σ.symm l)) (σ j) x := by
      funext l
      rcases eq_or_ne l (σ j) with rfl | hl
      · simp
      · have hl' : σ.symm l ≠ j := fun e => hl (by rw [← e, Equiv.apply_symm_apply])
        simp [Function.update_of_ne hl, Function.update_of_ne hl']
    rw [hu]
    exact hF.apply_eq_of_sameParam _ (hbr j b)
  have hp := hpos (fun l => w (σ.symm l)) (σ j) (by simpa using hj)
  rw [hF.velocity_eq_of_sameParam _ (hbr j true), hF.velocity_eq_of_sameParam _ (hbr j false),
    hpt true, hpt false]
  cases hs : s j
  · simpa [hs] using hp
  · simp only [Bool.xor_true, Bool.not_true, Bool.not_false]
    rw [← neg_sub, tripleProduct_swap_neg]
    exact hp

/-- The extension of an invariant of knots to singular knots does not depend on the positive
resolution: for a function of knots in `ℝ³` that takes the same value on isotopic knots, the
alternating sums over any two positive resolutions of one singular knot are equal. -/
theorem sum_eq_of_isPositiveResolution {A : Type*} [AddCommGroup A] {k : ℕ}
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A}
    (hv : ∀ L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      L.IsotopicB L' → v L = v L')
    {K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k}
    {T T' : (Fin k → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hT : K.IsPositiveResolution T) (hT' : K.IsPositiveResolution T') :
    ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • v (T ε) =
      ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
        v (T' ε) := by
  have key : ∀ T : (Fin k → Bool) →
      Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsPositiveResolution T →
      ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • v (T ε) =
        singVal (curveVal v) (K 0) (fun j => (K.branch j true).2)
          fun j => (K.branch j false).2 := by
    rintro T ⟨F, hF, hpos, hTF⟩
    have hX := isPosUnfOn_of_isUnfolding K hF hpos 2
    have hcorner : ∀ ε, (fun u t => F u 0 t) (cubeCorner 1 ε) = T ε 0 := by
      intro ε
      funext t
      rw [hTF ε 0 t]
      rfl
    rw [sum_eq_cornerSum_curveVal v T (X := fun u t => F u 0 t) hcorner,
      cornerSum_eq_singVal (isIsotopyInvariant_curveVal hv) hX one_pos (by norm_num)]
    congr 1
    funext t
    exact hF.apply_zero 0 t
  rw [key T hT, key T' hT']

/-- A singular link with many double points and a positive resolution of it: for every `k` there
is a singular link with two components that meet in `k + 1` double points, and a positive
resolution of it in which the linking number of the member `ε` is minus the number of entries
false of `ε`. Each double point resolved to a positive crossing instead of a negative one raises
the linking number by one. -/
theorem exists_isPositiveResolution_linkingNumber (k : ℕ) :
    ∃ (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 (k + 1))
      (T : (Fin (k + 1) → Bool) →
        Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2),
      (∀ j, (K.branch j true).1 = 0 ∧ (K.branch j false).1 = 1) ∧ K.IsPositiveResolution T ∧
        ∀ ε, (T ε).linkingNumber 0 1 = -((Finset.univ.filter fun j => ε j = false).card : ℤ) :=
  ⟨wavyLink k, wavyResolution k, fun _ => ⟨rfl, rfl⟩,
    ⟨wavyFamily (k + 1), isUnfolding_wavyFamily k,
      fun u j _ => tripleProduct_velocity_wavyFamily_pos k u j, fun _ _ _ => rfl⟩,
    linkingNumber_wavyResolution k⟩

/-- Resolving one double point. Let `T` be a positive resolution of a singular link `K` with
`k + 1` double points and `j` one of the double points. The members of `T` named `b` at `j` form
a positive resolution of a singular link with `k` double points, which are the other double
points of `K` with the same preimages: this is `K` with the `j`-th double point replaced by a
positive crossing if `b` is true and by a negative crossing if `b` is false. -/
theorem exists_isPositiveResolution_insertNth {n k : ℕ}
    {K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n (k + 1)}
    {T : (Fin (k + 1) → Bool) →
      Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hT : K.IsPositiveResolution T) (j : Fin (k + 1)) (b : Bool) :
    ∃ K' : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n k,
      (∀ l, K'.branch l = K.branch (j.succAbove l)) ∧
        K'.IsPositiveResolution fun ε => T (j.insertNth b ε) := by
  obtain ⟨F, hF, hpos, hTF⟩ := hT
  have he : Function.Injective j.succAbove := Fin.succAbove_right_injective
  have hu := faceCentre_eq_zero_iff j.succAbove fun _ => b
  refine ⟨hF.face he hu, fun l => rfl, _, hF.isUnfolding_face he hu, fun w l hl => ?_,
    fun ε i t => ?_⟩
  · have h := hpos (Function.extend j.succAbove w
        fun j' => if j' ∈ Set.range j.succAbove then 0 else if b then 1 else -1) (j.succAbove l)
      (by rw [he.extend_apply]; exact hl)
    simp only [← he.extend_update] at h
    exact h
  · rw [hTF, extend_corner he, Cube.extend_succAbove]

/-! ### Existence of positive resolutions -/

/-- Every singular link in `ℝ³` has a positive complete resolution: the first branch through
each double point is pushed off the second one in the direction of the cross product of their
velocities. -/
theorem exists_isPositiveResolution {n k : ℕ}
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n k) :
    ∃ T : (Fin k → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      K.IsPositiveResolution T := by
  have hvel : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ),
      velocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ t = deriv γ t := mfderiv_apply_one_eq_deriv
  have hmf : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ),
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ t ≠ 0 ↔ deriv γ t ≠ 0 := by
    intro γ t
    refine ⟨fun h h0 => h ?_, mfderiv_ne_zero_of_deriv_ne_zero⟩
    rw [mfderiv_eq_fderiv, ← toSpanSingleton_deriv, h0, ContinuousLinearMap.toSpanSingleton_zero]
    rfl
  -- the singular link in terms of ordinary derivatives
  have h1 : ∀ i, ContDiff ℝ ∞ (K i) := fun i => contMDiff_iff_contDiff.1 (K.contMDiff i)
  have h2 : ∀ i t, deriv (K i) t ≠ 0 := fun i t => (hmf _ _).1 (K.mfderiv_ne_zero i t)
  have h5 : ∀ j, LinearIndependent ℝ ![deriv (K (K.branch j true).1) (K.branch j true).2,
      deriv (K (K.branch j false).1) (K.branch j false).2] := by
    intro j
    have h := K.transversal j
    simp only [hvel] at h
    exact h
  -- push the first branch off in the direction of the cross product
  have hpos : ∀ j, 0 < tripleProduct (deriv (K (K.branch j true).1) (K.branch j true).2)
      (deriv (K (K.branch j false).1) (K.branch j false).2)
      (cross (deriv (K (K.branch j true).1) (K.branch j true).2)
        (deriv (K (K.branch j false).1) (K.branch j false).2)) :=
    fun j => tripleProduct_cross_pos (h5 j)
  obtain ⟨Γ, hs, h0, himm, heq, hfr⟩ := Pushoff.exists_unfolding h1 h2 K.eq_iff K.branch_injective
    fun j => linearIndependent_of_tripleProduct_ne_zero (hpos j).ne'
  have hwall : ∀ (u : Fin k → ℝ) (j : Fin k),
      deriv (fun s => Γ (Function.update u j s) (K.branch j true).1 (K.branch j true).2) 0 -
        deriv (fun s => Γ (Function.update u j s) (K.branch j false).1 (K.branch j false).2) 0 =
      cross (deriv (K (K.branch j true).1) (K.branch j true).2)
        (deriv (K (K.branch j false).1) (K.branch j false).2) := by
    intro u j
    obtain ⟨-, ht, hf⟩ := hfr u j
    rw [ht, hf, sub_zero]
  have hΓ : K.IsUnfolding Γ := by
    unfold IsUnfolding
    simp only [hvel, hmf, contMDiff_pi_prod_iff_contDiff]
    refine ⟨hs, h0, himm, heq, fun u j _ => ?_⟩
    rw [(hfr u j).1 true, (hfr u j).1 false, hwall u j]
    exact linearIndependent_of_tripleProduct_ne_zero (hpos j).ne'
  have hne : ∀ (ε : Fin k → Bool) (j : Fin k), (if ε j then (1 : ℝ) else -1) ≠ 0 := fun ε j => by
    split_ifs <;> norm_num
  refine ⟨fun ε =>
    { toFun := Γ fun j => if ε j then 1 else -1
      contMDiff' := fun i => (hΓ.1 i).comp (contMDiff_const.prodMk contMDiff_id)
      periodic' := fun i t => (heq _ (i, t + 2 * Real.pi) (i, t)).2 (Or.inl ⟨rfl, 1, by simp⟩)
      mfderiv_ne_zero' := fun i t => hΓ.2.2.1 _ i t
      injective' := fun i j s t h => by
        rcases (heq _ (i, s) (j, t)).1 h with h1 | ⟨l, -, hl, -⟩
        · exact h1
        · exact absurd hl (hne ε l) }, Γ, hΓ, fun u j _ => ?_, fun _ _ _ => rfl⟩
  simp only [hvel]
  rw [(hfr u j).1 true, (hfr u j).1 false, hwall u j]
  exact hpos j

/-! ### Symbols -/

section Symbol

variable {n : ℕ} {A : Type*} [AddCommGroup A]

/-- The symbol of an invariant of order at most `d` vanishes on every chord diagram with more
than `d` chords. -/
theorem isSymbolAt_zero_of_order_lt {d : ℕ}
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n → A}
    (hv : Link.IsVassilievOfOrderLE d v) {D : OnCircles n} (hD : d < D.order) :
    IsSymbolAt v D 0 := by
  refine ⟨⟨hv.1, fun k K T hk hT => hv.2 k K T (hD.trans hk) hT⟩, fun k K T hK hT => ?_⟩
  have hk : d < k := by
    rw [← order_chordDiagram K, hK]
    exact hD
  exact hv.2 k K T hk (isUnsignedResolution_of_isPositiveResolution hT)

/-- The symbol of a constant function vanishes on every chord diagram with at least one
chord. -/
theorem isSymbolAt_const_zero (c : A) {D : OnCircles n} (hD : 0 < D.order) :
    IsSymbolAt (fun _ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n => c)
      D 0 := by
  refine ⟨⟨fun _ _ _ => rfl, fun k _ _ hk _ => ?_⟩, fun k K T hK _ => ?_⟩
  · have : Nonempty (Fin k) := ⟨⟨0, lt_of_le_of_lt (Nat.zero_le _) hk⟩⟩
    exact Cube.sum_const_eq_zero c
  have hk : 0 < k := by
    rw [← order_chordDiagram K, hK]
    exact hD
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact Cube.sum_const_eq_zero c

/-- On the chord diagram without chords the symbol of `v` has the value `r` exactly when `v` is
the constant function `r`: a singular link without double points is a link, and the extension
of `v` takes on it the value of `v`. -/
theorem isSymbolAt_empty_iff
    (v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n → A) (r : A)
    (h : IsCode fun _ : Fin n => []) :
    IsSymbolAt v (OnCircles.mk (fun _ => []) h) r ↔ ∀ L, v L = r := by
  constructor
  · intro hs L
    have h1 := hs.2 0 (ofLink L) (fun _ => L) (chordDiagram_of_zero _ h)
      ((isPositiveResolution_zero_iff _ _).2 fun _ _ _ => rfl)
    simpa using h1
  · intro hv
    refine ⟨⟨fun L L' _ => by rw [hv L, hv L'], fun k K T hk _ => ?_⟩, fun k K T hK _ => ?_⟩
    · have : Nonempty (Fin k) := ⟨⟨0, lt_of_le_of_lt (Nat.zero_le _) hk⟩⟩
      simp only [hv]
      exact Cube.sum_const_eq_zero r
    have hk : k = 0 := by
      rw [← order_chordDiagram K, hK, OnCircles.order_mk]
      simp
    subst hk
    simp [hv]

/-- The value of the symbol at a chord diagram is additive in the invariant. -/
theorem isSymbolAt_add
    {v w : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n → A}
    {D : OnCircles n} {r s : A} (hv : IsSymbolAt v D r) (hw : IsSymbolAt w D s) :
    IsSymbolAt (v + w) D (r + s) := by
  refine ⟨⟨fun L L' h => ?_, fun k K T hk hT => ?_⟩, fun k K T hK hT => ?_⟩
  · simp only [Pi.add_apply, hv.1.1 L L' h, hw.1.1 L L' h]
  · simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, hv.1.2 k K T hk hT,
      hw.1.2 k K T hk hT, add_zero]
  simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, hv.2 k K T hK hT, hw.2 k K T hK hT]

/-- The value of the symbol at a chord diagram changes sign with the invariant. -/
theorem isSymbolAt_neg
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n → A}
    {D : OnCircles n} {r : A} (hv : IsSymbolAt v D r) : IsSymbolAt (-v) D (-r) := by
  refine ⟨⟨fun L L' h => ?_, fun k K T hk hT => ?_⟩, fun k K T hK hT => ?_⟩
  · simp only [Pi.neg_apply, hv.1.1 L L' h]
  · simp only [Pi.neg_apply, smul_neg, Finset.sum_neg_distrib, hv.1.2 k K T hk hT, neg_zero]
  simp only [Pi.neg_apply, smul_neg, Finset.sum_neg_distrib, hv.2 k K T hK hT]

/-- The symbol of an invariant has at most one value at the chord diagram of a singular link in
`ℝ³`: every singular link has a positive complete resolution, and the value is the alternating
sum over it. -/
theorem isSymbolAt_unique_of_chordDiagram_eq {k : ℕ}
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n k)
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n → A}
    {D : ChordDiagram.OnCircles n} (hD : K.chordDiagram = D) {r r' : A}
    (h : IsSymbolAt v D r) (h' : IsSymbolAt v D r') : r = r' := by
  obtain ⟨T, hT⟩ := exists_isPositiveResolution K
  rw [← h.2 k K T hD hT, ← h'.2 k K T hD hT]

/-- The symbol of a constant function in order `0` is the constant. -/
theorem isSymbol_zero_const (c : A) :
    IsSymbol 0
      (fun _ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n => c)
      fun _ => c := by
  intro D
  refine ⟨⟨fun _ _ _ => rfl, fun k _ _ hk _ => ?_⟩, fun k K T hK _ => ?_⟩
  · have : Nonempty (Fin k) := ⟨⟨0, lt_of_le_of_lt (Nat.zero_le _) hk⟩⟩
    exact Cube.sum_const_eq_zero c
  have hk : k = 0 := by
    rw [← order_chordDiagram K, hK]
    exact D.2
  subst hk
  simp

/-- The symbol in order `d'` of an invariant of order at most `d < d'` is zero. -/
theorem isSymbol_zero_of_order_lt {d d' : ℕ}
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n → A}
    (hv : Link.IsVassilievOfOrderLE d v) (h : d < d') : IsSymbol d' v fun _ => 0 :=
  fun D => isSymbolAt_zero_of_order_lt hv (by rw [D.2]; exact h)

end Symbol

/-- The symbol of a knot invariant has at most one value at every chord diagram on the circle:
every such diagram is the chord diagram of a singular knot. -/
theorem isSymbolAt_unique {A : Type*} [AddCommGroup A]
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A}
    {D : OnCircles 1} {r r' : A} (h : IsSymbolAt v D r) (h' : IsSymbolAt v D r') : r = r' := by
  obtain ⟨k, K, hK⟩ := exists_chordDiagram_eq D
  exact isSymbolAt_unique_of_chordDiagram_eq K hK h h'

/-- A knot invariant has at most one symbol in every order. -/
theorem isSymbol_unique {A : Type*} [AddCommGroup A] {d : ℕ}
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A}
    {f g : {D : OnCircles 1 // D.order = d} → A} (hf : IsSymbol d v f) (hg : IsSymbol d v g) :
    f = g :=
  funext fun D => isSymbolAt_unique (hf D) (hg D)

/-- For a function of knots in `ℝ³` that takes the same value on isotopic knots, the value of
the symbol at the chord diagram of a singular knot, if there is one, can be read off from any
one positive resolution of any one singular knot with that diagram. This is the source's form
of the symbol: the value of the extended invariant on a singular knot with the given diagram. -/
theorem isSymbolAt_eq_sum {A : Type*} [AddCommGroup A] {k : ℕ}
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A}
    {K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k}
    {T : (Fin k → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hT : K.IsPositiveResolution T) {r : A} (h : IsSymbolAt v K.chordDiagram r) :
    r = ∑ ε : Fin k → Bool,
      (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • v (T ε) :=
  (h.2 k K T rfl hT).symm

/-- **The value on a singular knot depends only on its chord diagram** (CDM, Proposition 3.4.2).
Let `v` be a knot invariant of order at most `d`.  If two singular knots with `d` double points
have the same chord diagram, then the extension of `v` takes the same value on them: the
alternating sums of `v` over a positive resolution of the one and over a positive resolution of
the other are equal. -/
theorem sum_eq_of_chordDiagram_eq {A : Type*} [AddCommGroup A] {d : ℕ}
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A}
    (hv : Link.IsVassilievOfOrderLE d v)
    (K K' : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 d)
    (h : K.chordDiagram = K'.chordDiagram)
    {T T' : (Fin d → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hT : K.IsPositiveResolution T) (hT' : K'.IsPositiveResolution T') :
    ∑ ε : Fin d → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • v (T ε) =
      ∑ ε : Fin d → Bool,
        (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • v (T' ε) := by
  have hs := isSymbol_braidSymbol hv ⟨K'.chordDiagram, order_chordDiagram K'⟩
  rw [hs.2 d K T h hT, hs.2 d K' T' rfl hT']

/-- **The symbol exists** (CDM, Proposition 3.4.2): a knot invariant of order at most the order
of a chord diagram `D` on the circle has exactly one value of the symbol at `D`. -/
theorem existsUnique_isSymbolAt {A : Type*} [AddCommGroup A]
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A}
    (D : OnCircles 1) (hv : Link.IsVassilievOfOrderLE D.order v) : ∃! r : A, IsSymbolAt v D r :=
  ⟨_, isSymbol_braidSymbol hv ⟨D, rfl⟩, fun _ hr =>
    isSymbolAt_unique hr (isSymbol_braidSymbol hv ⟨D, rfl⟩)⟩

/-- A knot invariant of order at most `d` has exactly one symbol in order `d`. -/
theorem existsUnique_isSymbol {A : Type*} [AddCommGroup A] {d : ℕ}
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A}
    (hv : Link.IsVassilievOfOrderLE d v) :
    ∃! f : {D : OnCircles 1 // D.order = d} → A, IsSymbol d v f :=
  ⟨_, isSymbol_braidSymbol hv, fun _ hf => isSymbol_unique hf (isSymbol_braidSymbol hv)⟩

/-- **The Vassiliev skein relation** for the values of the symbol. At a chord diagram `D` with
`k + 1` chords, `r` is the value of the symbol of an invariant `v` of order at most `k + 1`
exactly when, for every singular link `K`
with chord diagram `D`, every positive resolution `T` of `K` and any one double point `j`, the
alternating sum of `v` over the members of `T` named true at `j` minus that over the members
named false at `j` is `r`. These two families are positive resolutions of `K` with the `j`-th
double point replaced by a positive and by a negative crossing
(`exists_isPositiveResolution_insertNth`), so this reads `v(K) = v(K₊) - v(K₋)`. -/
theorem isSymbolAt_iff_insertNth {A : Type*} [AddCommGroup A] {n k : ℕ}
    (v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n → A)
    (hv : Link.IsVassilievOfOrderLE (k + 1) v)
    {D : OnCircles n} (hD : D.order = k + 1) (j : Fin (k + 1)) (r : A) :
    IsSymbolAt v D r ↔
      ∀ (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n (k + 1))
        (T : (Fin (k + 1) → Bool) →
          Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n),
        K.chordDiagram = D → K.IsPositiveResolution T →
          ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun l => ε l = false).card •
              v (T (j.insertNth true ε)) -
            ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun l => ε l = false).card •
              v (T (j.insertNth false ε)) = r := by
  constructor
  · intro h K T hK hT
    rw [← h.2 (k + 1) K T hK hT]
    exact (Cube.sum_insertNth (fun ε => v (T ε)) j).symm
  · intro h
    refine ⟨hD.symm ▸ hv, fun k' K T hK hT => ?_⟩
    have hk : k' = k + 1 := by rw [← order_chordDiagram K, hK, hD]
    subst hk
    rw [← h K T hK hT]
    exact Cube.sum_insertNth (fun ε => v (T ε)) j

/-- The symbol of the linking number of the two components of a link takes the value `1` at the
chord joining the two circles: the linking number of the positive resolution of a double point
between the two components exceeds that of the negative one by one. -/
theorem isSymbolAt_linkingNumber_mixed :
    IsSymbolAt
      (fun L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 =>
        L.linkingNumber 0 1) (OnCircles.mk ![[0], [0]] (by decide)) 1 := by
  refine ⟨?_, fun k K T hK hT => ?_⟩
  · rw [OnCircles.order_mk]
    simpa using Link.isVassilievOfOrderLE_one_linkingNumber 0 1
  have hk : k = 1 := by
    rw [← order_chordDiagram K, hK, OnCircles.order_mk]
    simp
  subst hk
  have hne : (K.branch 0 true).1 ≠ (K.branch 0 false).1 :=
    fun h => chordDiagram_ne_of_not_mixed K h _ hK
  have h1 := linkingNumber_sub_of_isPositiveResolution hne hT
  have h2 := Cube.sum_fin_one fun η => (T η).linkingNumber 0 1
  refine h2.trans ?_
  have hc : ((K.branch 0 true).1 = 0 ∧ (K.branch 0 false).1 = 1) ∨
      ((K.branch 0 true).1 = 1 ∧ (K.branch 0 false).1 = 0) := by
    generalize (K.branch 0 true).1 = c at hne
    generalize (K.branch 0 false).1 = c' at hne
    fin_cases c <;> fin_cases c' <;> simp at hne ⊢
  rcases hc with ⟨hc, hc'⟩ | ⟨hc, hc'⟩
  · rw [hc, hc'] at h1
    exact h1
  · rw [hc, hc', Link.linkingNumber_symm, Link.linkingNumber_symm (T fun _ => false)] at h1
    exact h1

/-- The symbol of the linking number of the two components takes the value `0` at the chord
diagrams with one chord that has both feet on one circle, and at every chord diagram with more
than one chord. -/
theorem isSymbolAt_linkingNumber_zero {D : OnCircles 2}
    (hD : D ≠ OnCircles.mk ![[0], [0]] (by decide)) (hD' : 0 < D.order) :
    IsSymbolAt
      (fun L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 =>
        L.linkingNumber 0 1) D 0 := by
  refine ⟨⟨(Link.isVassilievOfOrderLE_one_linkingNumber 0 1).1, fun k K T hk hT =>
    (Link.isVassilievOfOrderLE_one_linkingNumber 0 1).2 k K T (lt_of_le_of_lt hD' hk) hT⟩,
    fun k K T hK hT => ?_⟩
  have hk : 0 < k := by
    rw [← order_chordDiagram K, hK]
    exact hD'
  by_cases hk1 : 1 < k
  · exact (Link.isVassilievOfOrderLE_one_linkingNumber 0 1).2 k K T hk1
      (isUnsignedResolution_of_isPositiveResolution hT)
  · obtain rfl : k = 1 := by omega
    have h2 := Cube.sum_fin_one fun η => (T η).linkingNumber 0 1
    refine h2.trans ?_
    obtain ⟨F, hF, -, hTF⟩ := hT
    rw [sub_eq_zero]
    refine hF.linkingNumber_eq_of_not_mixed hTF fun c hc => hD ?_
    rw [← hK]
    cases c
    · have e : K.chordDiagram = ofEndpoints fun j b =>
          ((K.branch j b).1, toIcoMod Real.two_pi_pos 0 (K.branch j b).2) := rfl
      have hc1 : (K.branch 0 false).1 = 0 := hc.1
      have hc2 : (K.branch 0 true).1 = 1 := hc.2
      rw [e]
      refine Subtype.ext (congrArg codes (funext fun c => ?_))
      fin_cases c <;> simp [endpointWords, List.finRange, hc1, hc2]
    · exact chordDiagram_of_mixed K hc.1 hc.2 _

/-- The linking number of the two components is not constant, so its symbol has no value on the
diagram without chords on two circles. -/
theorem not_exists_isSymbolAt_linkingNumber_empty :
    ¬ ∃ r : ℤ, IsSymbolAt
      (fun L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 =>
        L.linkingNumber 0 1) (OnCircles.mk (fun _ => []) (by decide)) r := by
  rintro ⟨r, hr⟩
  rw [isSymbolAt_empty_iff] at hr
  have h1 : hopfLink.linkingNumber 0 1 = r := hr hopfLink
  have h2 : (unlink 2).linkingNumber 0 1 = r := hr (unlink 2)
  rw [Link.linkingNumber_hopfLink (by decide)] at h1
  rw [Link.linkingNumber_unlink] at h2
  omega

/-- The symbol of the linking number of the two components in order `1`: it is `1` on the chord
joining the two circles and `0` on the two diagrams whose chord has both feet on one circle. -/
theorem isSymbol_one_linkingNumber (f : {D : OnCircles 2 // D.order = 1} → ℤ)
    (h1 : ∀ D, D.1 = OnCircles.mk ![[0], [0]] (by decide) → f D = 1)
    (h0 : ∀ D, D.1 ≠ OnCircles.mk ![[0], [0]] (by decide) → f D = 0) :
    IsSymbol 1
      (fun L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 =>
        L.linkingNumber 0 1) f := by
  intro D
  by_cases hD : D.1 = OnCircles.mk ![[0], [0]] (by decide)
  · rw [h1 D hD, hD]
    exact isSymbolAt_linkingNumber_mixed
  · rw [h0 D hD]
    exact isSymbolAt_linkingNumber_zero hD (by rw [D.2]; exact one_pos)

/-- The symbol in order `d` is additive in the invariant: the sum of two invariants has the sum
of their symbols. -/
theorem isSymbol_add {A : Type*} [AddCommGroup A] {n d : ℕ}
    {v w : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n → A}
    {f g : {D : OnCircles n // D.order = d} → A} (hf : IsSymbol d v f) (hg : IsSymbol d w g) :
    IsSymbol d (v + w) (f + g) :=
  fun D => isSymbolAt_add (hf D) (hg D)

/-- An invariant that has a symbol in order `d` and is of order at most `d + 1` has the zero
symbol in order `d + 1`. By the Vassiliev skein relation the value of the extended invariant on a singular link
with `d + 1` double points is the difference of its values on the two resolutions of one double
point, and these are singular links with `d` double points and the same chord diagram. -/
theorem isSymbol_succ_zero_of_isSymbol {A : Type*} [AddCommGroup A] {n d : ℕ}
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n → A}
    {f : {D : OnCircles n // D.order = d} → A} (hf : IsSymbol d v f)
    (hv : Link.IsVassilievOfOrderLE (d + 1) v) :
    IsSymbol (d + 1) v fun _ => 0 := by
  intro D
  rw [isSymbolAt_iff_insertNth v hv D.2 0 0]
  intro K T _ hT
  obtain ⟨K₁, hb₁, hT₁⟩ := exists_isPositiveResolution_insertNth hT 0 true
  obtain ⟨K₂, hb₂, hT₂⟩ := exists_isPositiveResolution_insertNth hT 0 false
  have hD : K₂.chordDiagram = K₁.chordDiagram := by
    unfold MarkedSingularLink.chordDiagram
    congr 1
    funext l b
    rw [hb₁, hb₂]
  rw [(hf ⟨K₁.chordDiagram, order_chordDiagram K₁⟩).2 d K₁ _ rfl hT₁,
    (hf ⟨K₁.chordDiagram, order_chordDiagram K₁⟩).2 d K₂ _ hD hT₂, sub_self]

/-- A symbol in order `d` is had only by the invariants of order at most `d`, in the source's
setting `n = 1` and for every number `n` of components: for `n ≥ 1` there is a chord diagram of
order `d`, and for `n = 0` there is one link and every function is of order at most `d`. -/
theorem isVassilievOfOrderLE_of_isSymbol {A : Type*} [AddCommGroup A] {n d : ℕ}
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n → A}
    {f : {D : OnCircles n // D.order = d} → A} (hf : IsSymbol d v f) :
    Link.IsVassilievOfOrderLE d v := by
  rcases n with _ | n
  · refine ⟨fun L L' _ => ?_, fun k K T hk _ => ?_⟩
    · congr 1
      cases L; cases L'; congr
      funext i; exact i.elim0
    · exact (K.branch ⟨0, by omega⟩ true).1.elim0
  · have h := (hf ⟨ofEndpoints fun (_ : Fin d) _ => ((0 : Fin (n + 1)), (0 : ℝ)),
      order_ofEndpoints _⟩).1
    rwa [order_ofEndpoints] at h

/-- Something that has no symbol. The function `2 ^ lk` of the linking number `lk` of the two
components of a link, an isotopy invariant that is not a Vassiliev invariant, has no symbol in
any order `d`: its extension does not vanish on the singular link of two circles that meet in
`d + 1` double points, where its value is `(1 / 2) ^ (d + 1)`. -/
theorem not_exists_isSymbol_two_pow_linkingNumber (d : ℕ) :
    ¬ ∃ f : {D : OnCircles 2 // D.order = d} → ℚ, IsSymbol d
      (fun L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 =>
        (2 : ℚ) ^ L.linkingNumber 0 1) f := by
  rintro ⟨f, hf⟩
  obtain ⟨K, T, -, hT, -⟩ := exists_isPositiveResolution_linkingNumber d
  obtain ⟨K₁, -, -⟩ := exists_isPositiveResolution_insertNth hT 0 true
  have h := (hf ⟨K₁.chordDiagram, order_chordDiagram K₁⟩).1
  rw [order_chordDiagram K₁] at h
  exact not_isVassilievOfOrderLE_two_pow_linkingNumber d h

/-- A function of links that is not a Vassiliev invariant has no value of the symbol at any chord
diagram, also at a diagram where its extension is constant: at the chord with both feet on the
first of two circles the extension of `2 ^ lk` is `0`, a crossing change within a component not
changing the linking number `lk`. -/
theorem not_exists_isSymbolAt_two_pow_linkingNumber :
    ¬ ∃ r : ℚ, IsSymbolAt
      (fun L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 =>
        (2 : ℚ) ^ L.linkingNumber 0 1) (OnCircles.mk ![[0, 0], []] (by decide)) r := by
  rintro ⟨r, hr⟩
  exact not_isVassilievOfOrderLE_two_pow_linkingNumber _ hr.1

/-- A Vassiliev invariant whose order exceeds the number of chords has no value of the symbol,
also at a diagram where its extension is constant: the square of the linking number has order `2`,
and its extension is `0` at the chord with both feet on the first of two circles. -/
theorem not_exists_isSymbolAt_sq_linkingNumber :
    ¬ ∃ r : ℤ, IsSymbolAt
      (fun L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 =>
        L.linkingNumber 0 1 ^ 2) (OnCircles.mk ![[0, 0], []] (by decide)) r := by
  rintro ⟨r, hr⟩
  have h1 := hr.1.2 2 (wavyLink 1) (wavyResolution 1) (by rw [OnCircles.order_mk]; norm_num)
    (isUnsignedResolution_wavyResolution 1)
  simp only [linkingNumber_wavyResolution] at h1
  revert h1
  decide


/-! ### The modules of Vassiliev invariants -/

section Module

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The elements of `V_d` are the Vassiliev invariants of order at most `d`. -/
theorem mem_invariantsOfOrderLE_iff {d : ℕ}
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n → R} :
    v ∈ invariantsOfOrderLE R n d ↔ Link.IsVassilievOfOrderLE d v :=
  Iff.rfl

/-- The modules `V_d` increase with `d`. -/
theorem invariantsOfOrderLE_mono {d d' : ℕ} (h : d ≤ d') :
    invariantsOfOrderLE R n d ≤ invariantsOfOrderLE R n d' :=
  fun _ hv => ⟨hv.1, fun k K T hk hT => hv.2 k K T (lt_of_le_of_lt h hk) hT⟩

/-- The constant functions lie in `V_0`. -/
theorem const_mem_invariantsOfOrderLE (c : R) :
    (fun _ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n => c) ∈
      invariantsOfOrderLE R n 0 := by
  refine ⟨fun _ _ _ => rfl, fun k K T hk _ => ?_⟩
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact Cube.sum_const_eq_zero c

/-- An element of `V_d` takes the same value on isotopic links. -/
theorem eq_of_isotopic_of_mem {d : ℕ}
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n → R}
    (hv : v ∈ invariantsOfOrderLE R n d)
    {L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsotopicB L') : v L = v L' :=
  hv.1 L L' h

end Module

/-- The modules `V_d` in terms of positive resolutions, as in the source: a function of links
lies in `V_d` exactly when it takes the same value on isotopic links and its alternating sum
vanishes over every positive resolution of every singular link with more than `d` double points.
The resolutions that are not positive give nothing new: they are positive resolutions with some
of the names exchanged, which changes the alternating sum by a sign only. -/
theorem mem_invariantsOfOrderLE_iff_isPositiveResolution {R : Type*} [CommRing R] {n d : ℕ}
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n → R} :
    v ∈ invariantsOfOrderLE R n d ↔
      (∀ L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
        L.IsotopicB L' → v L = v L') ∧
      ∀ (k : ℕ) (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3)) n k)
        (T : (Fin k → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n),
        d < k → K.IsPositiveResolution T →
        ∑ ε : Fin k → Bool,
          (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • v (T ε) = 0 := by
  rw [mem_invariantsOfOrderLE_iff, Link.isVassilievOfOrderLE_iff_forall_pos]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun k K T hk ⟨F, hF, hpos, hT⟩ => h2 k K F T hk hF hpos hT⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun k K F T hk hF hpos hT => h2 k K T hk ⟨F, hF, hpos, hT⟩⟩

/-- The kernel of the symbol: an invariant of order at most `d + 1` has the zero symbol in order
`d + 1` exactly when it is of order at most `d`. -/
theorem isSymbol_zero_iff_mem {R : Type*} [CommRing R] {n d : ℕ}
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n → R}
    (hv : v ∈ invariantsOfOrderLE R n (d + 1)) :
    IsSymbol (d + 1) v (fun _ => 0) ↔ v ∈ invariantsOfOrderLE R n d := by
  constructor
  · intro h
    rw [mem_invariantsOfOrderLE_iff_isPositiveResolution]
    refine ⟨hv.1, fun k K T hk hT => ?_⟩
    by_cases hk' : d + 1 < k
    · exact hv.2 k K T hk' (isUnsignedResolution_of_isPositiveResolution hT)
    · obtain rfl : k = d + 1 := by omega
      exact (h ⟨K.chordDiagram, order_chordDiagram K⟩).2 (d + 1) K T rfl hT
  · intro h
    exact isSymbol_zero_of_order_lt h (Nat.lt_succ_self d)

/-- The symbol proper, as in the source: when the order of an invariant is exactly `d + 1`,
that is, it is of order at most `d + 1` and not at most `d`, its symbol in order `d + 1` is not
the zero function. -/
theorem exists_apply_ne_zero_of_isSymbol {R : Type*} [CommRing R] {n d : ℕ}
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n → R}
    (hv : Link.IsVassilievOfOrderLE (d + 1) v) (hv' : ¬ Link.IsVassilievOfOrderLE d v)
    {f : {D : OnCircles n // D.order = d + 1} → R} (hf : IsSymbol (d + 1) v f) :
    ∃ D, f D ≠ 0 := by
  by_contra h
  push_neg at h
  have e : f = fun _ => 0 := funext h
  exact hv' ((isSymbol_zero_iff_mem hv).1 (e ▸ hf))

/-- **Knot invariants of order zero** (CDM 3.3.1): for knots in `ℝ³`, the module `V_0` consists of
the constant functions. Every knot is turned into the trivial knot by crossing changes, and an
invariant of order `0` does not change under a crossing change. -/
theorem mem_invariantsOfOrderLE_zero_iff {R : Type*} [CommRing R]
    (v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → R) :
    v ∈ invariantsOfOrderLE R 1 0 ↔ ∃ c : R, v = fun _ => c := by
  constructor
  · intro hv
    exact ⟨v (unlink 1), funext fun K => Link.IsVassilievOfOrderLE.apply_eq_unlink_of_zero hv K⟩
  · rintro ⟨c, rfl⟩
    exact const_mem_invariantsOfOrderLE c

/-- **Knot invariants of order one** (CDM 3.3.2): for knots in `ℝ³`, `V_1 = V_0`. The only chord
diagram on the circle with one chord has an isolated chord, so the symbol in order `1` of an
invariant of order at most `1` vanishes by the one-term relation, and the invariant has order
`0`. -/
theorem invariantsOfOrderLE_one_eq_zero (R : Type*) [CommRing R] :
    invariantsOfOrderLE R 1 1 = invariantsOfOrderLE R 1 0 := by
  refine le_antisymm (fun v hv => ?_) (invariantsOfOrderLE_mono (Nat.zero_le 1))
  have key : ∀ D ∈ OnCircles.ofOrder 1 1, D.HasIsolatedChord := by decide
  have hv' : Link.IsVassilievOfOrderLE 1 v := hv
  refine (isSymbol_zero_iff_mem hv).1 fun D => ?_
  refine isSymbolAt_zero_of_cornerSum_eq_zero D.2 (key D.1 (OnCircles.mem_ofOrder.2 D.2)) hv'
    fun a b X j₀ hab hX hj => ?_
  exact cornerSum_eq_zero_of_isIsolatedChord (isIsotopyInvariant_curveVal hv'.1)
    (hasOrderLE_curveVal hv') hab hX hj one_pos (by norm_num)

/-- **Products of Vassiliev invariants** (CDM 3.2.3): the product of an invariant of order at
most `p` and an invariant of order at most `q` is an invariant of order at most `p + q`. -/
theorem mul_mem_invariantsOfOrderLE {R : Type*} [CommRing R] {n p q : ℕ}
    {v w : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n → R}
    (hv : v ∈ invariantsOfOrderLE R n p) (hw : w ∈ invariantsOfOrderLE R n q) :
    v * w ∈ invariantsOfOrderLE R n (p + q) :=
  Link.IsVassilievOfOrderLE.mul hv hw

/-- The modules `V_d` of real invariants of links with two components in `ℝ³` increase strictly
with `d`: a polynomial of degree `d + 1` in the linking number of the two components lies in
`V_(d+1)` and not in `V_d`. -/
theorem invariantsOfOrderLE_lt_succ (d : ℕ) :
    invariantsOfOrderLE ℝ 2 d < invariantsOfOrderLE ℝ 2 (d + 1) := by
  refine lt_of_le_of_ne (invariantsOfOrderLE_mono (Nat.le_succ d)) fun h => ?_
  obtain ⟨v, hv, hnv⟩ := exists_isVassilievOfOrderLE_succ_and_not d
  have hv' : v ∈ invariantsOfOrderLE ℝ 2 (d + 1) := hv
  rw [← h] at hv'
  exact hnv hv'

/-- The linking number of two components of a link lies in `V_1`. -/
theorem linkingNumber_mem_invariantsOfOrderLE_one {n : ℕ} (i i' : Fin n) :
    (fun L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n =>
      L.linkingNumber i i') ∈ invariantsOfOrderLE ℤ n 1 :=
  Link.isVassilievOfOrderLE_one_linkingNumber i i'

/-- The linking number of the two components of a link with two components does not lie in
`V_0`: it takes different values on the two resolutions of two circles meeting in a point. -/
theorem linkingNumber_not_mem_invariantsOfOrderLE_zero :
    (fun L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 =>
      L.linkingNumber 0 1) ∉ invariantsOfOrderLE ℤ 2 0 :=
  not_isVassilievOfOrderLE_zero_linkingNumber

/-- An isotopy invariant that is not a Vassiliev invariant: the function `2 ^ lk` of the linking
number `lk` of the two components lies in none of the modules `V_d`. -/
theorem two_pow_linkingNumber_not_mem_invariantsOfOrderLE (d : ℕ) :
    (fun L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 =>
      (2 : ℚ) ^ L.linkingNumber 0 1) ∉ invariantsOfOrderLE ℚ 2 d :=
  not_isVassilievOfOrderLE_two_pow_linkingNumber d

/-! ### Knots: the coefficients of the Jones polynomial -/

/-- The module `V_2` of knot invariants contains an invariant that is not constant: the
coefficient of `h ^ 2` in the Jones polynomial at `t = e ^ h`, which is `0` on the unknot and `-3`
on the two trefoils. -/
theorem exists_mem_invariantsOfOrderLE_two_jones :
    ∃ v ∈ invariantsOfOrderLE ℚ 1 2,
      (∀ (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
          (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o K → v K =
            PowerSeries.coeff 2 (LaurentPolynomial.expExpansion (1 / 2) (LinkPoly.jones D o))) ∧
        v unknot = 0 ∧ v leftTrefoil = -3 ∧ v rightTrefoil = -3 :=
  Link.Sanity.exists_isVassilievOfOrderLE_two_jones

/-- The module `V_3` of knot invariants contains an invariant that tells the left-handed trefoil
from its mirror image: the coefficient of `h ^ 3` in the Jones polynomial at `t = e ^ h`, which
is `0` on the unknot, `6` on the left-handed trefoil and `-6` on the right-handed trefoil. -/
theorem exists_mem_invariantsOfOrderLE_three_jones :
    ∃ v ∈ invariantsOfOrderLE ℚ 1 3,
      (∀ (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
          (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o K → v K =
            PowerSeries.coeff 3 (LaurentPolynomial.expExpansion (1 / 2) (LinkPoly.jones D o))) ∧
        v unknot = 0 ∧ v leftTrefoil = 6 ∧ v rightTrefoil = -6 :=
  Link.Sanity.exists_isVassilievOfOrderLE_three_jones

/-- **The coefficients of the Jones polynomial** (the theorem of Birman and Lin, CDM 3.6.1): for
every `d`, the module `V_d` of knot invariants contains the coefficient of `h ^ d` in the Jones
polynomial at `t = e ^ h`, a function of knots that is given by this coefficient on every
diagram of the knot. -/
theorem exists_mem_invariantsOfOrderLE_jones (d : ℕ) :
    ∃ v ∈ invariantsOfOrderLE ℚ 1 d,
      ∀ (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
        (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o K → v K =
          PowerSeries.coeff d (LaurentPolynomial.expExpansion (1 / 2) (LinkPoly.jones D o)) :=
  Link.Sanity.exists_isVassilievOfOrderLE_jones d

/-- **The first knot invariant that is not constant has order two** (CDM, Section 3.3): for
rational invariants of knots in `ℝ³`, `V_0 = V_1` is strictly contained in `V_2`. The coefficient
of `h ^ 2` of the Jones polynomial at `t = e ^ h` lies in `V_2` and is not constant. -/
theorem invariantsOfOrderLE_one_lt_two :
    invariantsOfOrderLE ℚ 1 1 < invariantsOfOrderLE ℚ 1 2 := by
  refine lt_of_le_of_ne (invariantsOfOrderLE_mono (by norm_num)) fun h => ?_
  obtain ⟨v, hv, -, h0, h3, -⟩ := exists_mem_invariantsOfOrderLE_two_jones
  rw [← h, invariantsOfOrderLE_one_eq_zero] at hv
  obtain ⟨c, rfl⟩ := (mem_invariantsOfOrderLE_zero_iff v).1 hv
  simp only at h0 h3
  rw [h0] at h3
  norm_num at h3

open Polynomial in
/-- The coefficients of the Conway polynomial, the first example of the source (3.1.4): for the
function `C` of knots in `ℝ³` given on every diagram by the Conway polynomial, the coefficient of
`z ^ n` lies in `V_n`, for every `n`.  The coefficient of `z ^ 2` lies in `V_2` and not in `V_1`:
it is `0` on the unknot and `1` on the left-handed trefoil. -/
theorem exists_coeff_conway_mem_invariantsOfOrderLE :
    ∃ C : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → Polynomial ℤ,
      (∀ (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
        (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o K → LinkPoly.conway D o = C K) ∧
      (∀ n : ℕ, (fun K => (C K).coeff n) ∈ invariantsOfOrderLE ℤ 1 n) ∧
      (fun K => (C K).coeff 2) ∉ invariantsOfOrderLE ℤ 1 1 := by
  obtain ⟨C, hC, hv, hU, hL, -⟩ := Link.Sanity.exists_isVassilievOfOrderLE_conway
  refine ⟨C, hC, hv, fun h => ?_⟩
  rw [invariantsOfOrderLE_one_eq_zero] at h
  obtain ⟨c, hc⟩ := (mem_invariantsOfOrderLE_zero_iff _).1 h
  have h1 := congrFun hc unknot
  have h2 := congrFun hc leftTrefoil
  simp only [hU, hL] at h1 h2
  rw [← h1] at h2
  simp [coeff_one, coeff_X_pow] at h2

open Polynomial in
/-- The symbol of the Casson invariant, the example that the source gives after the definition of
the symbol.  The Casson invariant of knots in `ℝ³` is the coefficient of `z ^ 2` of the Conway
polynomial, a Vassiliev invariant of order at most `2`.  Its symbol takes the value `1` at the
chord diagram with two crossing chords, `0 1 0 1`, and the value `0` at the chord diagram with two
parallel chords, `0 1 1 0`. -/
theorem exists_isSymbolAt_coeff_two_conway :
    ∃ C : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → Polynomial ℤ,
      (∀ (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
        (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o K → LinkPoly.conway D o = C K) ∧
      IsSymbolAt (fun K => (C K).coeff 2) (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) 1 ∧
      IsSymbolAt (fun K => (C K).coeff 2) (OnCircles.mk ![[0, 1, 1, 0]] (by decide)) 0 := by
  obtain ⟨C, hC, hv, hU, hL, -⟩ := Link.Sanity.exists_isVassilievOfOrderLE_conway
  have hU2 : (C unknot).coeff 2 = 0 := by rw [hU]; simp [coeff_one]
  have hL2 : (C leftTrefoil).coeff 2 = 1 := by rw [hL]; simp [coeff_one, coeff_X_pow]
  have h2 : Link.IsVassilievOfOrderLE 2 fun K => (C K).coeff 2 := hv 2
  have hsym := isSymbol_braidSymbol h2
  refine ⟨C, hC, ?_, ?_⟩
  · have hX := hsym ⟨OnCircles.mk ![[0, 1, 0, 1]] (by decide), by decide⟩
    have hval := apply_leftTrefoil_sub_apply_unknot _ h2.1 (by decide) hX
    simp only [hU2, hL2, sub_zero] at hval
    rw [hval]
    exact hX
  · have hP := hsym ⟨OnCircles.mk ![[0, 1, 1, 0]] (by decide), by decide⟩
    rw [braidSymbol_eq_zero_of_hasIsolatedChord h2 _ (by decide)] at hP
    exact hP

open Polynomial in
/-- The symbol of the Casson invariant as a function.  The coefficient of `z ^ 2` of the Conway
polynomial of knots has a symbol in order `2`, and every symbol of it in order `2` is the function
that is `1` at the diagram with two crossing chords and `0` at the diagram with two parallel
chords. -/
theorem exists_isSymbol_coeff_two_conway :
    ∃ C : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → Polynomial ℤ,
      (∀ (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
        (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o K → LinkPoly.conway D o = C K) ∧
      (∃ f, IsSymbol 2 (fun K => (C K).coeff 2) f) ∧
      ∀ f, IsSymbol 2 (fun K => (C K).coeff 2) f →
        f ⟨OnCircles.mk ![[0, 1, 0, 1]] (by decide), by decide⟩ = 1 ∧
          f ⟨OnCircles.mk ![[0, 1, 1, 0]] (by decide), by decide⟩ = 0 := by
  obtain ⟨C, hC, hX, hP⟩ := exists_isSymbolAt_coeff_two_conway
  obtain ⟨C', hC', hv, -⟩ := exists_coeff_conway_mem_invariantsOfOrderLE
  have hCC : C' = C := by
    funext K
    obtain ⟨P, o, hPo⟩ := Diagram.PD.exists_isDiagramOf_link K
    rw [← hC' K P o hPo, hC K P o hPo]
  subst hCC
  refine ⟨C', hC, ⟨_, isSymbol_braidSymbol (hv 2)⟩, fun f hf => ⟨?_, ?_⟩⟩
  · exact isSymbolAt_unique (hf ⟨OnCircles.mk ![[0, 1, 0, 1]] (by decide), by decide⟩) hX
  · exact isSymbolAt_unique (hf ⟨OnCircles.mk ![[0, 1, 1, 0]] (by decide), by decide⟩) hP

/-! ### The one-term relation -/

/-- **The one-term relation** (CDM 4.2.2): the symbol of a knot invariant of order at most `d`
vanishes at every chord diagram of order `d` on the circle that has an isolated chord, a chord
that no other chord crosses.  The double point of an isolated chord divides the singular knot
into two closed parts without further double points in common, and the two resolutions of this
double point are isotopic, so the extended invariant vanishes on the singular knot. -/
theorem isSymbolAt_zero_of_hasIsolatedChord {A : Type*} [AddCommGroup A] {d : ℕ}
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A}
    (hv : Link.IsVassilievOfOrderLE d v) {D : OnCircles 1} (hD : D.order = d)
    (h : D.HasIsolatedChord) : IsSymbolAt v D 0 := by
  have hs := isSymbol_braidSymbol hv ⟨D, hD⟩
  rwa [braidSymbol_eq_zero_of_hasIsolatedChord hv ⟨D, hD⟩ h] at hs

/-- The one-term relation for symbols: the symbol in order `d` of a knot invariant of order at
most `d` takes the value `0` at every chord diagram with an isolated chord. -/
theorem apply_eq_zero_of_isSymbol_of_hasIsolatedChord {A : Type*} [AddCommGroup A] {d : ℕ}
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A}
    (hv : Link.IsVassilievOfOrderLE d v) {f : {D : OnCircles 1 // D.order = d} → A}
    (hf : IsSymbol d v f) (D : {D : OnCircles 1 // D.order = d}) (h : D.1.HasIsolatedChord) :
    f D = 0 :=
  isSymbolAt_unique (hf D) (isSymbolAt_zero_of_hasIsolatedChord hv D.2 h)

/-- The symbol of a multiple is the multiple of the symbol. -/
theorem isSymbolAt_smul {R : Type*} [CommRing R] {n : ℕ}
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n → R}
    {D : OnCircles n} {r : R} (c : R) (hv : IsSymbolAt v D r) : IsSymbolAt (c • v) D (c * r) := by
  refine ⟨(invariantsOfOrderLE R n D.order).smul_mem c hv.1, fun k K T hK hT => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_smul_comm, ← Finset.mul_sum, hv.2 k K T hK hT]

/-- **The symbol of a product** (CDM 4.5.1): for knot invariants `v` and `w` of orders at most `p`
and `q`, the value of the symbol of `v * w` at the chord diagram of a singular knot `K` with
`k = p + q` double points is the sum, over the ways of choosing `p` of the chords, of the value of
the symbol of `v` at these chords times that of the symbol of `w` at the other `q`. -/
theorem isSymbolAt_mul {R : Type*} [CommRing R] {p q k : ℕ} (hk : k = p + q)
    {v w : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → R}
    (hv : Link.IsVassilievOfOrderLE p v) (hw : Link.IsVassilievOfOrderLE q w)
    {f g : OnCircles 1 → R} (hf : ∀ D : OnCircles 1, D.order = p → IsSymbolAt v D (f D))
    (hg : ∀ D : OnCircles 1, D.order = q → IsSymbolAt w D (g D))
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k) :
    IsSymbolAt (v * w) K.chordDiagram
      (∑ t ∈ (Finset.univ : Finset (Fin k)).powersetCard p,
        f (ofEndpoints (subEndpoints K.chordEnds t)) *
          g (ofEndpoints (subEndpoints K.chordEnds (Finset.univ \ t)))) := by
  have hvw : Link.IsVassilievOfOrderLE K.chordDiagram.order (v * w) := by
    rw [order_chordDiagram, hk]
    exact Link.IsVassilievOfOrderLE.mul hv hw
  obtain ⟨r, hr, -⟩ := existsUnique_isSymbolAt K.chordDiagram hvw
  obtain ⟨T, hT⟩ := exists_isPositiveResolution K
  have hres := isUnsignedResolution_of_isPositiveResolution hT
  have hsum : r = Cube.faceSum ((fun η => v (T η)) * fun η => w (T η)) Finset.univ
      fun _ => true := by
    rw [← hr.2 k K T rfl hT, Cube.faceSum_univ]
    rfl
  have hzero : ∀ {d : ℕ}
      {u : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → R},
      Link.IsVassilievOfOrderLE d u → ∀ t : Finset (Fin k), d < t.card →
        ∀ ε, Cube.faceSum (fun η => u (T η)) t ε = 0 := by
    intro d u hu t ht ε
    obtain ⟨s', hs't, hs'⟩ := Finset.exists_subset_card_eq (show d + 1 ≤ t.card by omega)
    exact Cube.faceSum_eq_zero_of_subset hs't (fun ε' => hu.faceSum_eq_zero hres hs' ε') ε
  rw [Cube.faceSum_mul_eq_sum p q (fun η => v (T η)) (fun η => w (T η))
      (fun t => f (ofEndpoints (subEndpoints K.chordEnds t)))
      (fun t => g (ofEndpoints (subEndpoints K.chordEnds t)))
      (hzero hv)
      (fun t ht ε => faceSum_eq_of_isSymbolAt hT v t _
        (hf _ (by rw [order_ofEndpoints, ht])) ε)
      (hzero hw)
      (fun t ht ε => faceSum_eq_of_isSymbolAt hT w t _
        (hg _ (by rw [order_ofEndpoints, ht])) ε)
      Finset.univ (by rw [Finset.card_univ, Fintype.card_fin, hk]) fun _ => true] at hsum
  exact hsum ▸ hr

/-! ### The symbol and the order of an invariant -/

/-- **The map `α_d : V_d → R^{A_d}` of the source**, for knots: the pairs of an invariant and its
symbol in order `d` are the graph of a linear map on `V_d`.  Its kernel is `V_{d-1}`, and `0` for
`d = 0`. -/
theorem exists_linearMap_isSymbol (R : Type*) [CommRing R] (d : ℕ) :
    ∃ α : invariantsOfOrderLE R 1 d →ₗ[R] {D : OnCircles 1 // D.order = d} → R,
      (∀ v f, IsSymbol d v f ↔ ∃ h : v ∈ invariantsOfOrderLE R 1 d, α ⟨v, h⟩ = f) ∧
        ∀ v, α v = 0 ↔ if d = 0 then v = 0 else v.1 ∈ invariantsOfOrderLE R 1 (d - 1) := by
  choose α hα using fun v : invariantsOfOrderLE R 1 d => (existsUnique_isSymbol v.2).exists
  refine ⟨⟨⟨α, fun v w => isSymbol_unique (hα _) (isSymbol_add (hα v) (hα w))⟩, fun c v =>
    isSymbol_unique (hα _) fun D => isSymbolAt_smul c (hα v D)⟩, fun v f => ⟨fun h =>
      ⟨isVassilievOfOrderLE_of_isSymbol h, isSymbol_unique (hα _) h⟩, ?_⟩, fun v => ?_⟩
  · rintro ⟨h, rfl⟩
    exact hα ⟨v, h⟩
  have hv : α v = (fun _ => 0) ↔ IsSymbol d v.1 fun _ => 0 :=
    ⟨fun h => h ▸ hα v, isSymbol_unique (hα v)⟩
  refine hv.trans ?_
  rcases d with _ | d
  · obtain ⟨c, hc⟩ := (mem_invariantsOfOrderLE_zero_iff v.1).1 v.2
    rw [if_pos rfl, ← Submodule.coe_eq_zero, hc]
    exact ⟨fun h => funext fun _ => congrFun (isSymbol_unique (isSymbol_zero_const c) h)
      ⟨OnCircles.mk (fun _ => []) (by decide), by decide⟩, fun h => h ▸ isSymbol_zero_const 0⟩
  · simpa using isSymbol_zero_iff_mem v.2

/-- **The symbol `symb v = α_n v` of the source**, where `n` is the order of `v`.  A knot invariant
`v ≠ 0` of finite order has exactly one symbol that is not the zero function, and has it in the
order `n` of `v`, the least `n` with `v ∈ V_n`. -/
theorem exists_eq_iff_isSymbol_and_ne_zero {R : Type*} [CommRing R] {d : ℕ}
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → R}
    (hv : v ∈ invariantsOfOrderLE R 1 d) (h0 : v ≠ 0) :
    ∃ symb : Σ n : ℕ, {D : OnCircles 1 // D.order = n} → R,
      IsLeast {n | v ∈ invariantsOfOrderLE R 1 n} symb.1 ∧
        ∀ f : Σ n : ℕ, {D : OnCircles 1 // D.order = n} → R,
          IsSymbol f.1 v f.2 ∧ f.2 ≠ 0 ↔ f = symb := by
  classical
  have hex : ∃ n, v ∈ invariantsOfOrderLE R 1 n := ⟨d, hv⟩
  have hn := Nat.find_spec hex
  obtain ⟨α, hα, hker⟩ := exists_linearMap_isSymbol R (Nat.find hex)
  refine ⟨⟨Nat.find hex, α ⟨v, hn⟩⟩, ⟨hn, fun m hm => Nat.find_min' hex hm⟩, ?_⟩
  rintro ⟨m, f⟩
  constructor
  · rintro ⟨hf, hne⟩
    have hm := isVassilievOfOrderLE_of_isSymbol hf
    obtain rfl : m = Nat.find hex := by
      refine (Nat.find_min' hex hm).eq_or_lt.elim Eq.symm fun h => (hne ?_).elim
      exact isSymbol_unique hf (isSymbol_zero_of_order_lt hn h)
    obtain ⟨_, rfl⟩ := (hα v f).1 hf
    rfl
  · rintro h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj h
    obtain rfl := eq_of_heq h
    refine ⟨(hα v _).2 ⟨hn, rfl⟩, fun h => ?_⟩
    have h' := (hker ⟨v, hn⟩).1 h
    split_ifs at h' with hz
    · exact h0 (congrArg Subtype.val h')
    · exact Nat.find_min hex (Nat.sub_one_lt hz) h'

end Sanity

end Vassiliev
