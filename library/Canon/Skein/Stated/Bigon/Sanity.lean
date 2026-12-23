import Canon.Lemmas.ComplementaryLemmas.SkeinStated.HorizontalStrands
import Canon.Lemmas.ComplementaryLemmas.SkeinStated.DiagramImage
import Canon.Lemmas.ComplementaryLemmas.SkeinStated.TurnedOver
import Canon.Skein.Stated.Bigon
import Canon.Skein.Bigon.Sanity
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

noncomputable section

open Set unitInterval TensorProduct ArcMarkedSurface Kauffman
open scoped Manifold
open CombinatorialTriangulation (triangleEdge)

local notation "½" => (⟨1 / 2, by norm_num, by norm_num⟩ : I)

namespace BigonSanity

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {F' : Type*} [TopologicalSpace F'] [ChartedSpace H F'] {S : ArcMarkedSurface 𝓝 F}
  {S' : ArcMarkedSurface 𝓝 F'} [FiniteDimensional ℝ E]
  [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
  [Fact (Module.finrank ℝ E = 2)]
  [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F'] [SecondCountableTopology F']
  (o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1))
  (o' : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F' × Icc (-1 : ℝ) 1)) (R : Type*) [CommRing R]
  (ω : Rˣ)

/-- The empty stated tangle. -/
def emptyStated (S : ArcMarkedSurface 𝓝 F) : S.StatedTangle where
  link := FramedLink.empty _
  κ := Empty
  arc := Empty.elim
  injective p _ _ := p.1.elim
  disjoint k := Empty.elim k
  link_mem k := Empty.elim k
  arc_mem a := a.elim
  end_mem a := a.elim
  end_vertical a := a.elim
  end_up a := a.elim
  heights_ne a := a.elim
  state a := a.elim

omit [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)] in
/-- A tangle with no closed component and no arc has empty ribbon. -/
theorem ribbon_eq_empty (L : S.Tangle) [IsEmpty L.link.ι] [IsEmpty L.κ] : L.ribbon = ∅ := by
  ext x
  simp only [Tangle.ribbon, FramedLink.ribbon, mem_union, mem_ofPred_eq, mem_empty_iff_false,
    iff_false]
  rintro (⟨k, -⟩ | ⟨a, -⟩)
  · exact isEmptyElim k
  · exact isEmptyElim a

/-- A stated tangle with empty ribbon is `1`. -/
theorem of_eq_one (L : S.StatedTangle) (h : L.ribbon = ∅) : StatedSkeinAlgebra.of S o R ω L = 1 :=
  (RingQuot.mkAlgHom_rel R (s := statedStackRel S o R ω) (Or.inr (Or.inl ⟨_, h, rfl, rfl⟩))).trans
    (map_one _)

/-- The empty tangle is its own positively ordered pushforward. -/
theorem isPushforward_empty {o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)}
    {o' : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F' × Icc (-1 : ℝ) 1)} (f : S.Embedding S' o o') :
    (emptyStated S).IsPushforward f (emptyStated S') := by
  have : IsEmpty (emptyStated S).link.ι := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty (emptyStated S').link.ι := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty (emptyStated S).κ := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty (emptyStated S').κ := inferInstanceAs (IsEmpty Empty)
  refine ⟨fun b x hx => ?_, Homeomorph.refl _, fun _ => rfl, fun _ _ _ h => h, ?_, ?_⟩
  · obtain ⟨a, -⟩ := hx; exact isEmptyElim a
  · rw [ribbon_eq_empty, ribbon_eq_empty, image_empty]
  · intro y v
    constructor
    · rintro ⟨a, -⟩; exact isEmptyElim a
    · rintro ⟨x, ⟨a, -⟩, -⟩; exact isEmptyElim a

variable {eL eR : S.Edge}

omit [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)] in
/-- Horizontal arcs live on a surface with exactly two edges, the two being `e_l` and `e_r`. -/
theorem horizontalArcs_edges {k : ℕ} {upL upR : Bool} (D : S.HorizontalArcs eL eR k upL upR) :
    Nat.card S.Edge = 2 ∧ IsEmpty (S.HorizontalArcs eL eL k upL upR) :=
  ⟨D.isBigon.1.1, ⟨fun D' => D'.isBigon.2 rfl⟩⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)] in
/-- In the order `o₊` the lowest end on `e_l` is that of the top arc; it carries `η 0`.
Catalogue: qt-def-bigon-polygon-with-two-marked-boundary-points-removed. -/
theorem state_last_left {k : ℕ} (D : S.HorizontalArcs eL eR (k + 1) false true)
    (η μ : Fin (k + 1) → ℤˣ) : D.state η μ (D.index (Fin.last k)) false = η 0 := by
  simp [HorizontalArcs.state]

omit [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)] in
/-- In `α_η^μ` the arc `i` carries `μ i` on `e_r`.
Catalogue: qt-def-bigon-polygon-with-two-marked-boundary-points-removed. -/
theorem state_right {k : ℕ} (D : S.HorizontalArcs eL eR k true true) (η μ : Fin k → ℤˣ)
    (i : Fin k) : D.state η μ (D.index i) true = μ i := by
  simp [HorizontalArcs.state]

omit [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)] in
/-- In the order `o₊` the bottom arc ends higher on `e_l` than the next one.
Catalogue: qt-def-bigon-polygon-with-two-marked-boundary-points-removed. -/
theorem heightL_antitone {k : ℕ} (D : S.HorizontalArcs eL eR (k + 2) false true) :
    ((D.tangle.arc (D.index 1) (½, 0, ½)).2 : ℝ) ≤ (D.tangle.arc (D.index 0) (½, 0, ½)).2 :=
  not_lt.1 fun h => Bool.false_ne_true ((D.heightL 0 1 (by simp)).1 h)

omit [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)] in
/-- No arcs is the empty diagram: there is no closed component either.
Catalogue: qt-def-bigon-polygon-with-two-marked-boundary-points-removed. -/
theorem horizontalArcs_zero_ribbon {upL upR : Bool} (D : S.HorizontalArcs eL eR 0 upL upR) :
    D.tangle.ribbon = ∅ := by
  have := D.isEmpty_link
  have : IsEmpty D.tangle.κ := ⟨fun a => (D.index.symm a).elim0⟩
  exact ribbon_eq_empty D.tangle

/-- `α_∅^∅ = 1`: no arcs is the empty diagram.
Catalogue: qt-def-bigon-polygon-with-two-marked-boundary-points-removed. -/
theorem horizontalArcs_zero {upL upR : Bool} (D : S.HorizontalArcs eL eR 0 upL upR)
    (η μ : Fin 0 → ℤˣ) : StatedSkeinAlgebra.horizontalArcs o R ω D η μ = 1 :=
  of_eq_one o R ω _ (horizontalArcs_zero_ribbon D)

section HeightExponent

open Finset

/-- Every sign is `1` or `-1`, so the two counts of a sign sequence add up to its length. -/
theorem card_one_add_card_neg_one {n : ℕ} (η : Fin n → ℤˣ) :
    (univ.filter (η · = 1)).card + (univ.filter (η · = -1)).card = n := by
  have h : univ.filter (η · = -1) = univ.filter (fun i => ¬ η i = 1) := by
    ext i
    simp only [mem_filter, Finset.mem_univ, true_and]
    rcases Int.units_eq_one_or (η i) with h | h <;> simp [h]
  rw [h, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]

/-- The division by `2` in `bigonHeightExponent` is exact: twice the exponent is
`2 n₊ n₋ + n₊ + n₋ - n₊² - n₋²`. -/
theorem two_mul_bigonHeightExponent {n : ℕ} (η : Fin n → ℤˣ) :
    2 * bigonHeightExponent η =
      2 * ((univ.filter (η · = 1)).card : ℤ) * ((univ.filter (η · = -1)).card : ℤ) +
        ((univ.filter (η · = 1)).card : ℤ) + ((univ.filter (η · = -1)).card : ℤ) -
        ((univ.filter (η · = 1)).card : ℤ) ^ 2 - ((univ.filter (η · = -1)).card : ℤ) ^ 2 := by
  simp only [bigonHeightExponent]
  generalize ((univ.filter (η · = 1)).card : ℤ) = p
  generalize ((univ.filter (η · = -1)).card : ℤ) = m
  have hp : Even (p * (p - 1)) := Int.even_mul_pred_self p
  have hm : Even (m * (m - 1)) := Int.even_mul_pred_self m
  have h2 : (2 : ℤ) ∣ 2 * p * m + p + m - p ^ 2 - m ^ 2 := by
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hm
    exact ⟨p * m - a - b, by linear_combination -ha - hb⟩
  exact Int.mul_ediv_cancel' h2

/-- The empty sequence has exponent `0`: no endpoints, nothing to exchange. -/
theorem bigonHeightExponent_empty : bigonHeightExponent (![] : Fin 0 → ℤˣ) = 0 := by decide

/-- A single arc has exponent `0`, whatever its state. -/
theorem bigonHeightExponent_single (ε : ℤˣ) : bigonHeightExponent ![ε] = 0 := by
  rcases Int.units_eq_one_or ε with h | h <;> subst h <;> decide

/-- `h(+, -) = 1`: two endpoints with different states give `q`. The pair `η = (+, -)` is the
left state of the element `α_{(+,-),(-,+)}` of `B_can`. -/
theorem bigonHeightExponent_pm : bigonHeightExponent ![(1 : ℤˣ), -1] = 1 := by decide

/-- `h(-, +) = 1`: the exponent does not see the order of the two states. -/
theorem bigonHeightExponent_mp : bigonHeightExponent ![(-1 : ℤˣ), 1] = 1 := by decide

/-- `h(+, +) = -1`: two endpoints with the same state give `q⁻¹`. -/
theorem bigonHeightExponent_pp : bigonHeightExponent ![(1 : ℤˣ), 1] = -1 := by decide

/-- `h(-, -) = -1`. -/
theorem bigonHeightExponent_mm : bigonHeightExponent ![(-1 : ℤˣ), -1] = -1 := by decide

/-- `h(+, +, -) = 1`: two pairs with different states and one pair with equal states. -/
theorem bigonHeightExponent_ppm : bigonHeightExponent ![(1 : ℤˣ), 1, -1] = 1 := by decide

/-- `h(+, +, +) = -3`: three pairs with equal states. -/
theorem bigonHeightExponent_ppp : bigonHeightExponent ![(1 : ℤˣ), 1, 1] = -3 := by decide

/-- `h(+, +, -, -) = 2`: four pairs with different states, two with equal states. -/
theorem bigonHeightExponent_ppmm : bigonHeightExponent ![(1 : ℤˣ), 1, -1, -1] = 2 := by
  decide

/-- The exponent depends on the states and not only on the number of arcs. -/
theorem bigonHeightExponent_pm_ne_pp :
    bigonHeightExponent ![(1 : ℤˣ), -1] ≠ bigonHeightExponent ![(1 : ℤˣ), 1] := by decide

/-- Putting one more endpoint with state `ε` in front of `η`: the reversal carries it past every
endpoint of `η`, which adds `1` for each state of `η` different from `ε` and `-1` for each equal
to `ε`. Together with the value `0` on the empty sequence this determines the exponent. -/
theorem bigonHeightExponent_vecCons {n : ℕ} (ε : ℤˣ) (η : Fin n → ℤˣ) :
    bigonHeightExponent (Matrix.vecCons ε η) =
      bigonHeightExponent η + ((univ.filter (η · ≠ ε)).card : ℤ) -
        ((univ.filter (η · = ε)).card : ℤ) := by
  have h1 : (univ.filter (η · ≠ (1 : ℤˣ))) = univ.filter (η · = -1) := by
    ext i
    simp only [mem_filter, Finset.mem_univ, true_and]
    rcases Int.units_eq_one_or (η i) with h | h <;> simp [h]
  have h2 : (univ.filter (η · ≠ (-1 : ℤˣ))) = univ.filter (η · = 1) := by
    ext i
    simp only [mem_filter, Finset.mem_univ, true_and]
    rcases Int.units_eq_one_or (η i) with h | h <;> simp [h]
  have hne : (1 : ℤˣ) ≠ -1 := by decide
  have key := two_mul_bigonHeightExponent (Matrix.vecCons ε η)
  have key' := two_mul_bigonHeightExponent η
  rcases Int.units_eq_one_or ε with h | h <;> subst h
  · rw [Fin.card_filter_univ_succ, Fin.card_filter_univ_succ] at key
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, if_true, hne, if_false] at key
    rw [h1]
    push_cast at key
    linarith
  · rw [Fin.card_filter_univ_succ, Fin.card_filter_univ_succ] at key
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, if_true, hne.symm, if_false] at key
    rw [h2]
    push_cast at key
    linarith

/-- The exponent counts the exchanged pairs: it is the sum over the pairs `i < j` of left
endpoints of `1` when the two states differ and `-1` when they agree. -/
theorem bigonHeightExponent_eq_sum {n : ℕ} (η : Fin n → ℤˣ) :
    bigonHeightExponent η = ∑ i, ∑ j ∈ Ioi i, (if η i = η j then -1 else 1 : ℤ) := by
  induction n with
  | zero =>
    have : η = ![] := Subsingleton.elim _ _
    subst this
    simp [bigonHeightExponent_empty]
  | succ n ih =>
    have hη : η = Matrix.vecCons (η 0) (Matrix.vecTail η) := (Matrix.cons_head_tail η).symm
    rw [Fin.sum_univ_succ, hη, bigonHeightExponent_vecCons, ih]
    have h0 : ∑ j ∈ Ioi (0 : Fin (n + 1)),
        (if Matrix.vecCons (η 0) (Matrix.vecTail η) 0 = Matrix.vecCons (η 0) (Matrix.vecTail η) j
          then -1 else 1 : ℤ) =
        ((univ.filter (Matrix.vecTail η · ≠ η 0)).card : ℤ) -
          ((univ.filter (Matrix.vecTail η · = η 0)).card : ℤ) := by
      rw [Fin.Ioi_zero_eq_map, sum_map]
      simp only [Fin.coe_succEmb, Matrix.cons_val_zero, Matrix.cons_val_succ]
      have hterm : ∀ j : Fin n, (if η 0 = Matrix.vecTail η j then -1 else 1 : ℤ) =
          (if Matrix.vecTail η j ≠ η 0 then 1 else 0) -
            (if Matrix.vecTail η j = η 0 then 1 else 0) := by
        intro j
        by_cases h : Matrix.vecTail η j = η 0
        · simp [h]
        · have h' : ¬ η 0 = Matrix.vecTail η j := fun h' => h h'.symm
          simp [h, h']
      simp only [hterm, sum_sub_distrib, sum_boole]
    rw [h0]
    have hs : ∀ i : Fin n, ∑ j ∈ Ioi i.succ,
        (if Matrix.vecCons (η 0) (Matrix.vecTail η) i.succ =
            Matrix.vecCons (η 0) (Matrix.vecTail η) j then -1 else 1 : ℤ) =
        ∑ j ∈ Ioi i, (if Matrix.vecTail η i = Matrix.vecTail η j then -1 else 1 : ℤ) := by
      intro i
      rw [Fin.Ioi_succ, sum_map]
      simp only [Fin.coe_succEmb, Matrix.cons_val_succ]
    simp only [hs]
    ring

/-- Exchanging the two states everywhere does not change the exponent. -/
theorem bigonHeightExponent_neg {n : ℕ} (η : Fin n → ℤˣ) :
    bigonHeightExponent (fun i => -η i) = bigonHeightExponent η := by
  have h1 : univ.filter (fun i => -η i = 1) = univ.filter (η · = -1) := by
    ext i; simp only [mem_filter, Finset.mem_univ, true_and, neg_eq_iff_eq_neg]
  have h2 : univ.filter (fun i => -η i = -1) = univ.filter (η · = 1) := by
    ext i; simp only [mem_filter, Finset.mem_univ, true_and, neg_inj]
  have key := two_mul_bigonHeightExponent (fun i => -η i)
  have key' := two_mul_bigonHeightExponent η
  rw [h1, h2] at key
  linarith

/-- The exponent only depends on how often each state occurs: it is unchanged when the
entries of the sequence are permuted. -/
theorem bigonHeightExponent_comp_perm {n : ℕ} (e : Equiv.Perm (Fin n)) (η : Fin n → ℤˣ) :
    bigonHeightExponent (η ∘ e) = bigonHeightExponent η := by
  have hc : ∀ u : ℤˣ, (univ.filter (fun i => (η ∘ e) i = u)).card =
      (univ.filter (η · = u)).card := fun u =>
    card_equiv e fun i => by
      simp only [mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
  have key := two_mul_bigonHeightExponent (η ∘ e)
  have key' := two_mul_bigonHeightExponent η
  rw [hc 1, hc (-1)] at key
  linarith

/-- On a constant sequence of length `n` every pair of endpoints has equal states, and the
exponent is `-n (n - 1) / 2`. -/
theorem two_mul_bigonHeightExponent_const (n : ℕ) (ε : ℤˣ) :
    2 * bigonHeightExponent (fun _ : Fin n => ε) = -((n : ℤ) * (n - 1)) := by
  have hne : (1 : ℤˣ) ≠ -1 := by decide
  rw [two_mul_bigonHeightExponent]
  rcases Int.units_eq_one_or ε with h | h <;> subst h
  · simp only [filter_true_of_mem, Finset.mem_univ, implies_true, card_univ, Fintype.card_fin, hne,
      filter_false, Finset.card_empty, Nat.cast_zero]
    ring
  · simp only [filter_true_of_mem, Finset.mem_univ, implies_true, card_univ, Fintype.card_fin,
      hne.symm, filter_false, Finset.card_empty, Nat.cast_zero]
    ring

end HeightExponent

/-- `C = !![0, q^{-1/2}; -q^{-5/2}, 0]`.
Catalogue: qt-not-matrices-a-and-c-for-the-bigon-algebra-presentation. -/
theorem bigonConstMatrix_eq :
    bigonConstMatrix R ω = !![0, ((ω⁻¹ : Rˣ) : R); -((ω⁻¹ ^ 5 : Rˣ) : R), 0] := by
  have h : (1 : ℤˣ) ≠ -1 := by decide
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bigonConstMatrix, cMatrix, h, h.symm]

/-- `A₊₋ = α_{+-}`: row the state on `e_l` (`t = 0`), column the state on `e_r`.
Catalogue: qt-not-matrices-a-and-c-for-the-bigon-algebra-presentation. -/
theorem bigonGenMatrix_zero_one (α : S.Tangle) (hα : α.IsSimpleArc eL eR) :
    StatedSkeinAlgebra.bigonGenMatrix S o R ω α hα 0 1 =
      StatedSkeinAlgebra.of S o R ω ⟨α, fun _ e => cond e (-1) 1⟩ := rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)] in
/-- Switching states twice is the identity.
Catalogue: qt-con-the-diagrams-and-used-to-define-counit-and-antipode. -/
theorem switchStates_switchStates (L : S.StatedTangle) (P : S.Edge → Prop) :
    (L.switchStates P).switchStates P = L := by
  obtain ⟨T, s⟩ := L
  simp only [StatedTangle.switchStates, StatedTangle.mk.injEq, true_and, heq_eq_eq]
  funext a e
  split_ifs with h
  · exact (ite_cond_eq_true _ _ (eq_true h)).trans (neg_neg _)
  · exact ite_cond_eq_false _ _ (eq_false h)

omit [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)] in
/-- Switching at every edge negates every state (every end lies over an edge).
Catalogue: qt-con-the-diagrams-and-used-to-define-counit-and-antipode. -/
theorem switchStates_true_state (L : S.StatedTangle) (a : L.κ) (e : Bool) :
    (L.switchStates fun _ => True).state a e = -L.state a e := by
  obtain ⟨b, hb⟩ := (L.end_mem a e ½).1
  simp only [StatedTangle.switchStates]
  rw [if_pos ⟨b, trivial, hb⟩]

/-- A state `v` of `α` gives the state `-v` on `α''`.
Catalogue: qt-con-the-diagrams-and-used-to-define-counit-and-antipode. -/
theorem isAntipodeDiagram_hasState (rot : S.Embedding S o o) {L L' : S.StatedTangle}
    (h : L.IsAntipodeDiagram rot eL eR L') {x : F × Icc (-1 : ℝ) 1} {v : ℤˣ} (hx : L.HasState x v) :
    ∃ y, L'.HasState y (-v) := by
  obtain ⟨-, -, -, φ, -, -, -, -, hst⟩ := h
  obtain ⟨a, e, s, rfl, rfl⟩ := hx
  exact ⟨_, (hst _ _).2 ⟨_, ⟨a, e, s, rfl, switchStates_true_state L a e⟩, rfl⟩⟩

/-- A state `v` at an end over `e_r` gives the state `-v` on `α'`.
Catalogue: qt-con-the-diagrams-and-used-to-define-counit-and-antipode. -/
theorem isCounitDiagram_hasState (ι : S.Embedding S' o o') {L : S.StatedTangle}
    {L' : S'.StatedTangle} (h : L.IsCounitDiagram ι eL eR L') (a : L.κ) (e : Bool)
    (he : (L.arc a (½, cond e 1 0, ½)).1 ∈ range (S.edge eR)) :
    ∃ y, L'.HasState y (-L.state a e) := by
  obtain ⟨-, -, -, φ, -, -, -, -, hst⟩ := h
  refine ⟨_, (hst _ _).2 ⟨_, ⟨a, e, ½, rfl, ?_⟩, rfl⟩⟩
  simp only [StatedTangle.switchStates]
  rw [if_pos ⟨eR, rfl, he⟩]

/-- The heights go up along every edge exactly when the order is positive. -/
theorem forall_isOrderedOn_one_iff (L : S.Tangle) :
    (∀ b, ComplementaryLemmas.StatedDiagram.IsOrderedOn o b 1 L) ↔ L.IsPositivelyOrdered o := by
  refine forall_congr' fun b => forall₂_congr fun x _ => forall₂_congr fun y _ => ?_
  simp only [Units.val_one, Int.cast_one, one_mul]

/-- The diagram `α''` is unique up to isotopy, so its class in the skein algebra depends on `α`
alone.
Catalogue: qt-con-the-diagrams-and-used-to-define-counit-and-antipode. -/
theorem isAntipodeDiagram_unique (rot : S.Embedding S o o) {L L₁ L₂ : S.StatedTangle}
    (h₁ : L.IsAntipodeDiagram rot eL eR L₁) (h₂ : L.IsAntipodeDiagram rot eL eR L₂) :
    L₁.Isotopic L₂ := by
  refine ComplementaryLemmas.StatedDiagram.isotopic_of_isImage h₁.2.2.2 h₂.2.2.2 fun b => ?_
  obtain ⟨c, -, hc⟩ := (Nat.card_eq_two_iff' eL).1 h₁.1.1.1
  by_cases hb : b = eL
  · subst hb
    exact ⟨-1, h₁.2.2.1.2, h₂.2.2.1.2⟩
  · obtain rfl : b = eR := (hc b hb).trans (hc eR h₁.1.2.1.symm).symm
    exact ⟨1, h₁.2.2.1.1, h₂.2.2.1.1⟩

/-- The diagram `α'` is unique up to isotopy, so its class in the skein algebra depends on `α`
alone.
Catalogue: qt-con-the-diagrams-and-used-to-define-counit-and-antipode. -/
theorem isCounitDiagram_unique (ι : S.Embedding S' o o') {L : S.StatedTangle}
    {L₁ L₂ : S'.StatedTangle}
    (h₁ : L.IsCounitDiagram ι eL eR L₁) (h₂ : L.IsCounitDiagram ι eL eR L₂) : L₁.Isotopic L₂ :=
  ComplementaryLemmas.StatedDiagram.isotopic_of_isImage h₁.2.2.2 h₂.2.2.2 fun b =>
    ⟨-1, h₁.2.2.1 b, h₂.2.2.1 b⟩

/-- The identity is not the rotation: it fixes `e_l`.
Catalogue: qt-def-rotation-involution-rot-on-s-b. -/
theorem rot_ne_id (r : BigonRotation S o R ω eL eR) : r.rot.toFun ≠ ContinuousMap.id F := by
  intro h
  obtain ⟨φ, -, hφ⟩ := r.rot.edge_map eL
  have h2 : S.edge eL 0 = S.edge eR (φ 0) := by simpa [h, r.target_eL] using hφ 0
  exact r.isBigon.2 (congrArg Prod.fst (@S.injective (eL, 0) (eR, φ 0) h2))

/-- `rot_*(1) = 1`.
Catalogue: qt-def-rotation-involution-rot-on-s-b. -/
theorem rotStar_one (r : BigonRotation S o R ω eL eR) : r.rotStar.toLinearMap 1 = 1 := by
  have : IsEmpty (emptyStated S).link.ι := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty (emptyStated S).κ := inferInstanceAs (IsEmpty Empty)
  have h1 := of_eq_one o R ω (emptyStated S) (ribbon_eq_empty _)
  have := r.rotStar.map_of (emptyStated S) (emptyStated S) (isPushforward_empty r.rot).1
    (isPushforward_empty r.rot)
  rwa [h1] at this

variable {n : ℕ} {eL' eR' : S'.Edge} {π : C(F ⊕ F, F')}

/-- The splitting of a surface glued from two copies of `S` along `e_r = e_l` sends `[L₀]` to
`[L₁] ⊗ [L₂]` when `L₀` is cut into `L₁` (left) and `L₂` (right) with no arc. -/
theorem comul_of_split (d : SplitGluing R ω S' o' S S o o eR eL π)
    (L₀ : S'.StatedTangle) (L₁ L₂ : S.StatedTangle) (T : (S.sum S).Tangle) [IsEmpty T.κ]
    [IsEmpty L₁.κ] [IsEmpty L₂.κ] (hT : π.prodMap (.id _) '' T.ribbon = L₀.ribbon)
    (hs : T.ribbon = (fun x => (Sum.inl x.1, x.2)) '' L₁.ribbon ∪
      (fun x => (Sum.inr x.1, x.2)) '' L₂.ribbon) :
    d.split.toLinearMap (d.gluing.toLinearMap (StatedSkeinAlgebra.of S' o' R ω L₀)) =
      StatedSkeinAlgebra.of S o R ω L₁ ⊗ₜ StatedSkeinAlgebra.of S o R ω L₂ := by
  have hends : T.ends = ∅ := eq_empty_of_forall_notMem fun _ ⟨a, _⟩ => isEmptyElim a
  have hm : T.IsMatchedCut (fun _ : Unit => (Sum.inl eR, Sum.inr eL)) π := fun _ => by
    simp only [hends, empty_inter]
  rw [d.gluing.map_of L₀ T hT hm, Finset.sum_eq_single_of_mem default ?mem ?zero]
  · refine d.split_of L₁ L₂ ⟨T, default⟩ hs fun z v => ⟨?_, ?_⟩
    · rintro ⟨a, -⟩; exact isEmptyElim a
    · rintro (⟨w, -, a, -⟩ | ⟨w, -, a, -⟩) <;> exact isEmptyElim a
  case mem =>
    refine (@Finset.mem_filter _ _ (_) _ _).2 ⟨@Finset.mem_univ _ (_) _, ?_, ?_⟩
    exacts [fun a => isEmptyElim a, fun _ a => isEmptyElim a]
  case zero => exact fun b _ hb => absurd (Subsingleton.elim b default) hb

open Classical in
/-- (40) for one arc: if the gluing cuts the arc `L₀` of `S'` into `α₁` in the left copy and `α₂`
in the right copy (both from `e_l` to `e_r ≠ e_l`, the end of `α₁` on `e_r` glued to that of `α₂`
on `e_l`), and `L₀` carries `ν` at the end of `α₁` and `μ` at that of `α₂`, then the splitting
sends `[L₀]` to `Σ_η α₁(ν, η) ⊗ α₂(η, μ)`. -/
theorem comul_arc (d : SplitGluing R ω S' o' S S o o eR eL π) (hne : eL ≠ eR)
    (L₀ : S'.StatedTangle)
    (T : (S.sum S).Tangle) (α₁ α₂ : S.Tangle) (hα₁ : α₁.IsArc eL eR) (hα₂ : α₂.IsArc eL eR)
    (a₁ a₂ : T.κ) (ha : a₁ ≠ a₂) (hκ : ∀ k, k = a₁ ∨ k = a₂) (b₁ : α₁.κ) (b₂ : α₂.κ)
    (harc₁ : ∀ y, T.arc a₁ y = (Sum.inl (α₁.arc b₁ y).1, (α₁.arc b₁ y).2))
    (harc₂ : ∀ y, T.arc a₂ y = (Sum.inr (α₂.arc b₂ y).1, (α₂.arc b₂ y).2))
    (hT : π.prodMap (.id _) '' T.ribbon = L₀.ribbon)
    (hs : T.ribbon = (fun x => (Sum.inl x.1, x.2)) '' α₁.ribbon ∪
      (fun x => (Sum.inr x.1, x.2)) '' α₂.ribbon)
    (hglue : π.prodMap (.id _) (T.arc a₁ (½, 1, ½)) = π.prodMap (.id _) (T.arc a₂ (½, 0, ½)))
    (ν μ : ℤˣ) (hν : ∀ v, L₀.HasState (π.prodMap (.id _) (T.arc a₁ (½, 0, ½))) v ↔ v = ν)
    (hμ : ∀ v, L₀.HasState (π.prodMap (.id _) (T.arc a₂ (½, 1, ½))) v ↔ v = μ) :
    d.split.toLinearMap (d.gluing.toLinearMap (StatedSkeinAlgebra.of S' o' R ω L₀)) = ∑ η : ℤˣ,
      StatedSkeinAlgebra.arcClass S o R ω α₁ ν η ⊗ₜ StatedSkeinAlgebra.arcClass S o R ω α₂ η μ := by
  have : Subsingleton α₁.κ := (Nat.card_eq_one_iff_unique.1 hα₁.2.1).1
  have : Subsingleton α₂.κ := (Nat.card_eq_one_iff_unique.1 hα₂.2.1).1
  have off : ∀ {y : F} {b c : S.Edge}, y ∈ range (S.edge b) → c ≠ b → y ∉ range (S.edge c) := by
    rintro y b c ⟨t, rfl⟩ hcb ⟨u, hu⟩
    exact hcb (congrArg Prod.fst (@S.injective (c, u) (b, t) hu))
  have inl_iff : ∀ {y : F} {b : S.Edge},
      (Sum.inl y : F ⊕ F) ∈ range ((S.sum S).edge (.inl b)) ↔ y ∈ range (S.edge b) :=
    ⟨fun ⟨t, ht⟩ => ⟨t, Sum.inl_injective ht⟩, fun ⟨t, ht⟩ => ⟨t, congrArg Sum.inl ht⟩⟩
  have inr_iff : ∀ {y : F} {b : S.Edge},
      (Sum.inr y : F ⊕ F) ∈ range ((S.sum S).edge (.inr b)) ↔ y ∈ range (S.edge b) :=
    ⟨fun ⟨t, ht⟩ => ⟨t, Sum.inr_injective ht⟩, fun ⟨t, ht⟩ => ⟨t, congrArg Sum.inr ht⟩⟩
  have inl_inr : ∀ {y : F} {b : S.Edge}, (Sum.inl y : F ⊕ F) ∉ range ((S.sum S).edge (.inr b)) :=
    fun ⟨_, ht⟩ => Sum.inr_ne_inl ht
  have inr_inl : ∀ {y : F} {b : S.Edge}, (Sum.inr y : F ⊕ F) ∉ range ((S.sum S).edge (.inl b)) :=
    fun ⟨_, ht⟩ => Sum.inl_ne_inr ht
  have e₁₀ := (hα₁.2.2 b₁).1
  have e₁₁ := (hα₁.2.2 b₁).2
  have e₂₀ := (hα₂.2.2 b₂).1
  have e₂₁ := (hα₂.2.2 b₂).2
  let s : ℤˣ → T.κ → Bool → ℤˣ := fun η k e => if k = a₁ then cond e η ν else cond e μ η
  have hs₁ : ∀ η e, s η a₁ e = cond e η ν := fun η e => if_pos rfl
  have hs₂ : ∀ η e, s η a₂ e = cond e μ η := fun η e => if_neg ha.symm
  have cut : ∀ s', T.IsCutState (fun _ : Unit => (Sum.inl eR, Sum.inr eL)) π L₀ s' ↔
      ∃ η, s η = s' := by
    intro s'
    constructor
    · intro h
      refine ⟨s' a₁ true, funext fun k => funext fun e => ?_⟩
      rcases hκ k with rfl | rfl <;> cases e
      · rw [hs₁]
        refine ((hν _).1 (h.1 k false fun _ hm => ?_)).symm
        simp only [cond_false, harc₁] at hm
        rcases hm with hm | hm
        · exact off e₁₀ hne.symm (inl_iff.1 hm)
        · exact inl_inr hm
      · rw [hs₁]; rfl
      · rw [hs₂]
        refine (h.2 () a₁ true k false ?_ ?_ hglue)
        · simp only [cond_true, harc₁]; exact inl_iff.2 e₁₁
        · simp only [cond_false, harc₂]; exact inr_iff.2 e₂₀
      · rw [hs₂]
        refine ((hμ _).1 (h.1 k true fun _ hm => ?_)).symm
        simp only [cond_true, harc₂] at hm
        rcases hm with hm | hm
        · exact inr_inl hm
        · exact off e₂₁ hne (inr_iff.1 hm)
    · rintro ⟨η, rfl⟩
      refine ⟨fun k e hoff => ?_, fun _ k e k' e' hk hk' _ => ?_⟩
      · rcases hκ k with rfl | rfl <;> cases e
        · rw [hs₁]; exact (hν _).2 rfl
        · refine absurd (Or.inl ?_) (hoff ())
          simp only [cond_true, harc₁]; exact inl_iff.2 e₁₁
        · refine absurd (Or.inr ?_) (hoff ())
          simp only [cond_false, harc₂]; exact inr_iff.2 e₂₀
        · rw [hs₂]; exact (hμ _).2 rfl
      ·
        have k₁ : k = a₁ ∧ e = true := by
          rcases hκ k with rfl | rfl
          · cases e
            · simp only [cond_false, harc₁] at hk; exact absurd (inl_iff.1 hk) (off e₁₀ hne.symm)
            · exact ⟨rfl, rfl⟩
          · simp only [harc₂] at hk; exact absurd hk inr_inl
        have k₂ : k' = a₂ ∧ e' = false := by
          rcases hκ k' with rfl | rfl
          · simp only [harc₁] at hk'; exact absurd hk' inl_inr
          · cases e'
            · exact ⟨rfl, rfl⟩
            · simp only [cond_true, harc₂] at hk'; exact absurd (inr_iff.1 hk') (off e₂₁ hne)
        obtain ⟨rfl, rfl⟩ := k₁
        obtain ⟨rfl, rfl⟩ := k₂
        rw [hs₁, hs₂]; rfl
  have hinj : Function.Injective s := fun η η' h => by
    simpa only [hs₁, cond_true] using congrFun (congrFun h a₁) true
  have hfilt : Finset.univ.filter (T.IsCutState (fun _ : Unit => (Sum.inl eR, Sum.inr eL)) π L₀) =
      Finset.univ.image s := by
    ext s'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact cut s'
  have endsR : {x ∈ T.ends | x.1 ∈ range ((S.sum S).edge (.inl eR))} = {T.arc a₁ (½, 1, ½)} := by
    ext x
    constructor
    · rintro ⟨⟨k, e, rfl⟩, hk⟩
      rcases hκ k with rfl | rfl
      · cases e
        · simp only [cond_false, harc₁] at hk; exact absurd (inl_iff.1 hk) (off e₁₀ hne.symm)
        · rfl
      · simp only [harc₂] at hk; exact absurd hk inr_inl
    · rintro rfl
      exact ⟨⟨a₁, true, rfl⟩, by simp only [harc₁]; exact inl_iff.2 e₁₁⟩
  have endsL : {x ∈ T.ends | x.1 ∈ range ((S.sum S).edge (.inr eL))} = {T.arc a₂ (½, 0, ½)} := by
    ext x
    constructor
    · rintro ⟨⟨k, e, rfl⟩, hk⟩
      rcases hκ k with rfl | rfl
      · simp only [harc₁] at hk; exact absurd hk inl_inr
      · cases e
        · rfl
        · simp only [cond_true, harc₂] at hk; exact absurd (inr_iff.1 hk) (off e₂₁ hne)
    · rintro rfl
      exact ⟨⟨a₂, false, rfl⟩, by simp only [harc₂]; exact inr_iff.2 e₂₀⟩
  have hm : T.IsMatchedCut (fun _ : Unit => (Sum.inl eR, Sum.inr eL)) π := fun _ => by
    change π.prodMap (.id _) '' {x ∈ T.ends | x.1 ∈ range ((S.sum S).edge (.inl eR))} =
      π.prodMap (.id _) '' {x ∈ T.ends | x.1 ∈ range ((S.sum S).edge (.inr eL))}
    rw [endsR, endsL, image_singleton, image_singleton, hglue]
  rw [d.gluing.map_of L₀ T hT hm, hfilt, Finset.sum_image fun η _ η' _ h => hinj h,
    AlgEquiv.toLinearMap_apply, map_sum]
  refine Finset.sum_congr rfl fun η _ => d.split_of ⟨α₁, fun _ e => cond e η ν⟩
    ⟨α₂, fun _ e => cond e μ η⟩ ⟨T, s η⟩ hs fun z v => ⟨?_, ?_⟩
  · rintro ⟨k, e, t, rfl, rfl⟩
    rcases hκ k with h | h <;> subst k
    · exact Or.inl ⟨_, (harc₁ _).symm, b₁, e, t, rfl, (hs₁ η e).symm⟩
    · exact Or.inr ⟨_, (harc₂ _).symm, b₂, e, t, rfl, (hs₂ η e).symm⟩
  · rintro (⟨w, rfl, k, e, t, rfl, rfl⟩ | ⟨w, rfl, k, e, t, rfl, rfl⟩)
    · obtain rfl := Subsingleton.elim k b₁
      exact ⟨a₁, e, t, harc₁ _, hs₁ η e⟩
    · obtain rfl := Subsingleton.elim k b₂
      exact ⟨a₂, e, t, harc₂ _, hs₂ η e⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
  [Fact (Module.finrank ℝ E = 2)] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F']
  [SecondCountableTopology F'] in
/-- An inclusion as complement of arcs is not onto when there is a hole: the open strip round the
arc of that hole is left out. -/
theorem not_surjective_of_isPairedHoleComplement {f left right : C(F, F')} {cut : Set F'}
    {J : Set I} (h : S.IsPairedHoleComplement f left right cut J) {P : Set F} (hP : S.IsHole P) :
    ¬ Function.Surjective f := by
  obtain ⟨D, -, hr, -⟩ := h
  intro hf
  have hmem : D ⟨P, hP⟩ (½, 0) ∈ ⋃ P, D P '' (Ioo 0 1 ×ˢ univ) :=
    mem_iUnion.2 ⟨_, (½, 0), ⟨⟨Subtype.mk_lt_mk.2 (by norm_num), Subtype.mk_lt_mk.2 (by norm_num)⟩,
      mem_univ _⟩, rfl⟩
  rw [hf.range_eq] at hr
  exact hr.subset (mem_univ _) hmem

omit [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
  [Fact (Module.finrank ℝ E = 2)] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F']
  [SecondCountableTopology F'] in
/-- Without holes there are no arcs, and the inclusion is onto (the case `n = 0` of the coproduct).
-/
theorem surjective_of_isPairedHoleComplement {f left right : C(F, F')} {cut : Set F'}
    {J : Set I} (h : S.IsPairedHoleComplement f left right cut J) (hn : ∀ P, ¬ S.IsHole P) :
    Function.Surjective f := by
  obtain ⟨D, -, hr, -⟩ := h
  have : IsEmpty {P : Set F // S.IsHole P} := ⟨fun P => hn _ P.2⟩
  exact range_eq_univ.1 (by rw [hr, iUnion_of_empty, compl_empty])

variable {F₀ : Type*} [TopologicalSpace F₀]
  [ChartedSpace H F₀] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F₀]
  [SecondCountableTopology F₀]
  {B : ArcMarkedSurface 𝓝 F₀} {oB : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F₀ × Icc (-1 : ℝ) 1)}
  {bL bR : B.Edge}

/-- With a hole, `ι : Bₙ → B₂ₙ` is not onto. -/
theorem puncturedBigon_incl_not_surjective
    (h : PuncturedBigonHopf S o R ω S' o' n eL eR eL' eR' π B oB bL bR) {P : Set F}
    (hP : S.IsHole P) : ¬ Function.Surjective h.incl.toFun :=
  not_surjective_of_isPairedHoleComplement h.incl_arcs hP

/-- `ε(α_{ij}) = δ_{ij}` (48) for `x` sent to `α_{ij}` by `Bₙ ↪ B`.
Catalogue: qt-con-geometric-coproduct-counit-and-antipode-on-s-b. -/
theorem counit_arc (h : PuncturedBigonHopf S o R ω S' o' n eL eR eL' eR' π B oB bL bR)
    (x : StatedSkeinAlgebra S o R ω) (α : B.Tangle) (hα : α.IsSimpleArc bL bR) (i j : ℤˣ)
    (hx : h.fillStar.toLinearMap x = StatedSkeinAlgebra.arcClass B oB R ω α i j) :
    h.counit x = if i = j then 1 else 0 := by
  rw [← h.bigonCounit_arc α hα i j, ← hx]
  rfl

/-- The antipode is given on every stated tangle, for every tangle can be turned over.
Catalogue: qt-con-geometric-coproduct-counit-and-antipode-on-s-b. -/
theorem exists_antipode_of (h : PuncturedBigonHopf S o R ω S' o' n eL eR eL' eR' π B oB bL bR)
    (L : S.StatedTangle) : ∃ L' : S.StatedTangle,
      L'.ribbon = {y | ∃ x ∈ L.ribbon, y.1 = h.refl x.1 ∧ (y.2 : ℝ) = -x.2} ∧
      h.antipode (StatedSkeinAlgebra.of S o R ω L) =
        (((-1) ^ ((L.edgeDegree eL - L.edgeDegree eR) / 2) *
          ω ^ (2 * (L.edgeDegree eL - L.edgeDegree eR)) : Rˣ) : R) •
          StatedSkeinAlgebra.of S o R ω L' := by
  classical
  obtain ⟨c, -, hc⟩ := (Nat.card_eq_two_iff' eL).1 h.isPuncturedBigon.1.1.1
  have hedge : ∀ b t, h.refl (S.edge b t) ∈ range (S.edge (Equiv.swap eL eR b)) := fun b t => by
    by_cases hb : b = eL
    · subst hb
      rw [Equiv.swap_apply_left, h.refl_edge]
      exact ⟨_, rfl⟩
    · obtain rfl : b = eR := (hc b hb).trans (hc eR h.isPuncturedBigon.1.2.symm).symm
      rw [Equiv.swap_apply_right]
      refine ⟨σ t, ?_⟩
      rw [← h.refl_involutive (S.edge eL (σ t)), h.refl_edge, symm_symm]
  obtain ⟨L', hr, hs⟩ := ComplementaryLemmas.TurnedOver.exists_statedTangle h.refl
    (Equiv.swap eL eR).injective hedge L
  exact ⟨L', hr, h.antipode_of L L' hr hs⟩

/-- `S(α) = -q² α^rot` when `δ_{e_l}(α) - δ_{e_r}(α) = 2` (as for `α₊₋`, (52)).
Catalogue: qt-con-geometric-coproduct-counit-and-antipode-on-s-b. -/
theorem antipode_of_two (h : PuncturedBigonHopf S o R ω S' o' n eL eR eL' eR' π B oB bL bR)
    (L L' : S.StatedTangle)
    (hr : L'.ribbon = {y | ∃ x ∈ L.ribbon, y.1 = h.refl x.1 ∧ (y.2 : ℝ) = -x.2})
    (hs : ∀ y v, L'.HasState y v ↔ ∃ x, L.HasState x (-v) ∧ y.1 = h.refl x.1 ∧ (y.2 : ℝ) = -x.2)
    (hd : L.edgeDegree eL - L.edgeDegree eR = 2) :
    h.antipode (StatedSkeinAlgebra.of S o R ω L) =
      -((ω : R) ^ 4) • StatedSkeinAlgebra.of S o R ω L' := by
  rw [h.antipode_of L L' hr hs, hd]
  norm_num

/-- `Δ(x) = [L₁] ⊗ [L₂]` when `ι_*(x)` is cut into `L₁ ⊔ L₂` with no arc.
Catalogue: qt-con-geometric-coproduct-counit-and-antipode-on-s-b. -/
theorem puncturedComul_of_split
    (h : PuncturedBigonHopf S o R ω S' o' n eL eR eL' eR' π B oB bL bR)
    (x : StatedSkeinAlgebra S o R ω) (L₀ : S'.StatedTangle) (L₁ L₂ : S.StatedTangle)
    (T : (S.sum S).Tangle) [IsEmpty T.κ] [IsEmpty L₁.κ] [IsEmpty L₂.κ]
    (hx : h.inclStar.toLinearMap x = StatedSkeinAlgebra.of S' o' R ω L₀)
    (hT : π.prodMap (.id _) '' T.ribbon = L₀.ribbon)
    (hs : T.ribbon = (fun x => (Sum.inl x.1, x.2)) '' L₁.ribbon ∪
      (fun x => (Sum.inr x.1, x.2)) '' L₂.ribbon) :
    h.comul x = StatedSkeinAlgebra.of S o R ω L₁ ⊗ₜ StatedSkeinAlgebra.of S o R ω L₂ := by
  simp only [PuncturedBigonHopf.comul, LinearMap.coe_comp, Function.comp_apply, hx]
  exact comul_of_split o o' R ω h.doubling L₀ L₁ L₂ T hT hs

/-- `Δ(x) = split(y)` when `ι_*(x) = Ψ(y)`: `Ψ⁻¹` inverts the fusion.
Catalogue: qt-con-intrinsic-comultiplication-on-s-m-via-the-inclusion-into-m. -/
theorem monogonComul_of_fusion {a : S.Edge} {q : C((F ⊕ F) ⊕ stdSimplex ℝ (Fin 3), F')}
    (m : MonogonComul S o R ω S' o' n a q) (x : StatedSkeinAlgebra S o R ω)
    (y : StatedSkeinAlgebra (S.sum S) (o.sum o) R ω)
    (hx : m.inclStar.toLinearMap x = m.fusion.toLinearMap y) : m.comul x = m.split y := by
  simp only [MonogonComul.comul, LinearMap.coe_comp, Function.comp_apply, hx]
  rw [← LinearMap.comp_apply m.fusionInv, m.fusionInv_comp, LinearMap.id_apply,
    AlgHom.toLinearMap_apply]

/-- With a hole, `ι : Mₙ → M₂ₙ` is not onto. -/
theorem monogon_incl_not_surjective {a : S.Edge} {q : C((F ⊕ F) ⊕ stdSimplex ℝ (Fin 3), F')}
    (m : MonogonComul S o R ω S' o' n a q) {P : Set F} (hP : S.IsHole P) :
    ¬ Function.Surjective m.incl.toFun :=
  not_surjective_of_isPairedHoleComplement m.incl_arcs hP

/-- `Δ(1) = 1 ⊗ 1`: `ι_*`, `Ψ⁻¹` and the split carry the empty diagram to empty diagrams.
Catalogue: qt-con-intrinsic-comultiplication-on-s-m-via-the-inclusion-into-m. -/
theorem monogonComul_one {a : S.Edge} {q : C((F ⊕ F) ⊕ stdSimplex ℝ (Fin 3), F')}
    (m : MonogonComul S o R ω S' o' n a q) : m.comul 1 = 1 ⊗ₜ 1 := by
  have : IsEmpty (emptyStated S).link.ι := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty (emptyStated S).κ := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty (emptyStated S').link.ι := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty (emptyStated S').κ := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty (emptyStated (S.sum S)).link.ι := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty (emptyStated (S.sum S)).κ := inferInstanceAs (IsEmpty Empty)
  have hι := m.inclStar.map_of (emptyStated S) (emptyStated S')
    (fun _ x hx => by obtain ⟨k, -⟩ := hx; exact isEmptyElim k) (isPushforward_empty m.incl)
  have hΨ := m.fusion.map_of (emptyStated (S.sum S)) (emptyStated S') (by
    refine ⟨?_, fun y v => ⟨?_, ?_⟩, fun x hx => ?_⟩
    · rw [ribbon_eq_empty, ribbon_eq_empty, image_empty, empty_union]
      refine (eq_empty_of_forall_notMem fun _ h => ?_).symm
      obtain ⟨_, hx, -⟩ := h
      exact hx
    · rintro ⟨k, -⟩; exact isEmptyElim k
    · rintro ⟨x, ⟨k, -⟩, -⟩; exact isEmptyElim k
    · rw [ribbon_eq_empty] at hx; exact hx.elim)
  rw [of_eq_one o R ω _ (ribbon_eq_empty _), of_eq_one o' R ω _ (ribbon_eq_empty _)] at hι
  rw [of_eq_one (o.sum o) R ω _ (ribbon_eq_empty _), of_eq_one o' R ω _ (ribbon_eq_empty _)] at hΨ
  rw [monogonComul_of_fusion o o' R ω m 1 1 (hι.trans hΨ.symm), map_one,
    Algebra.TensorProduct.one_def]

/-- `T ∘ inv_{e_l} = f ∘ rot_*`.
Catalogue: qt-con-explicit-isomorphism-t-s-b-s-m. -/
theorem bigonMonogonIso_reorder {q : C(F ⊕ stdSimplex ℝ (Fin 3), F')}
    (T : BigonMonogonIso (eL := eL) (eR := eR) S o R ω S' o' q) (x : StatedSkeinAlgebra S o R ω) :
    T.toLinearMap (T.reorder x) = T.fusion.toLinearMap (T.rotation.rotStar.toLinearMap x) := by
  simp [BigonMonogonIso.toLinearMap]

open Classical in
/-- `inv_{e_l}` carries `C(+) = -q^{-5/2} = -ω⁻⁵` for a single end `u` over `e_l` stated `+`:
fails if the coefficient is dropped, or read off `C` with its indices swapped (`q^{-1/2}`).
Catalogue: qt-con-explicit-isomorphism-t-s-b-s-m. -/
theorem bigonMonogonIso_reorder_plus {q : C(F ⊕ stdSimplex ℝ (Fin 3), F')}
    (T : BigonMonogonIso (eL := eL) (eR := eR) S o R ω S' o' q) (L L' : S.StatedTangle)
    (φ : F × Icc (-1 : ℝ) 1 ≃ₜ F × Icc (-1 : ℝ) 1)
    (hpos : ∀ x ∈ L.ends, ∀ y ∈ L.ends, x.1 ∈ range (S.edge eL) → y.1 ∈ range (S.edge eL) →
      (x.2 : ℝ) < y.2 → ∃ T, S.IsEdgeChart o eL T ∧ ∃ p p' : SkeinCube, p.1.2.1 = -1 ∧
        p'.1.2.1 = -1 ∧ p.1.1 < p'.1.1 ∧ x.1 = (T p).1 ∧ y.1 = (T p').1)
    (hφ : ∀ x, (φ x).1 = x.1) (hmono : ∀ x y, x.1 = y.1 → (x.2 : ℝ) < y.2 →
      ((φ x).2 : ℝ) < (φ y).2) (hr : L'.ribbon = φ '' L.ribbon)
    (hs : ∀ y v, L'.HasState y v ↔ ∃ x, (L.switchStates (· = eL)).HasState x v ∧ φ x = y)
    (hb : ∀ b, ∀ x ∈ L.ends, ∀ y ∈ L.ends, x.1 ∈ range (S.edge b) → y.1 ∈ range (S.edge b) →
      (x.2 : ℝ) < y.2 → (((φ y).2 : ℝ) < (φ x).2 ↔ b = eL))
    (u : L.κ × Bool) (hu : ∀ w : L.κ × Bool,
      (L.arc w.1 (½, cond w.2 1 0, ½)).1 ∈ range (S.edge eL) ↔ w = u)
    (hst : L.state u.1 u.2 = 1) :
    T.reorder (StatedSkeinAlgebra.of S o R ω L) =
      -((ω⁻¹ ^ 5 : Rˣ) : R) • StatedSkeinAlgebra.of S o R ω L' := by
  have hmem : u ∈ Finset.univ.filter fun w : L.κ × Bool =>
      (L.arc w.1 (½, cond w.2 1 0, ½)).1 ∈ range (S.edge eL) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, (hu u).2 rfl⟩
  rw [T.reorder_of L L' φ hpos hφ hmono hr hs hb, Finset.prod_eq_single_of_mem u hmem
    fun w hw hne => absurd ((hu w).1 (Finset.mem_filter.1 hw).2) hne, hst]
  have h : (-1 : ℤˣ) ≠ 1 := by decide
  simp [cMatrix, h]

end BigonSanity

namespace BigonSanity

variable {k : Type*} [CommRing k]

/-- `ε(α_{ij}) = δ_{ij}` (48).
Catalogue: qt-def-counit-of-a-hopf-algebra. -/
theorem counit_gen (q : kˣ) (i j : Fin 2) :
    Coalgebra.counit (R := k) (QuantumSLTwo.gen i j : QuantumSLTwo k q) =
      if i = j then 1 else 0 := by
  change QuantumSLTwo.counitAlgHom _ = _
  simp [QuantumSLTwo.counitAlgHom]

/-- `ε(α₊₊ α₋₋) = 1`: `ε` is multiplicative.
Catalogue: qt-def-counit-of-a-hopf-algebra. -/
theorem counit_gen_mul (q : kˣ) :
    Coalgebra.counit (R := k)
      (QuantumSLTwo.gen 0 0 * QuantumSLTwo.gen 1 1 : QuantumSLTwo k q) = 1 := by
  change QuantumSLTwo.counitAlgHom _ = _
  simp [QuantumSLTwo.counitAlgHom]

/-- (52): `S(α₊₊) = α₋₋`, `S(α₋₋) = α₊₊`, `S(α₊₋) = -q² α₊₋`, `S(α₋₊) = -q⁻² α₋₊`, Costantino–Lê's
`q²` the parameter `q` here.
Catalogue: qt-def-antipode-of-a-hopf-algebra-2. -/
theorem antipode_gen (q : kˣ) :
    HopfAlgebraStruct.antipode k (QuantumSLTwo.gen 0 0 : QuantumSLTwo k q) =
        QuantumSLTwo.gen 1 1 ∧
      HopfAlgebraStruct.antipode k (QuantumSLTwo.gen 1 1 : QuantumSLTwo k q) =
        QuantumSLTwo.gen 0 0 ∧
      HopfAlgebraStruct.antipode k (QuantumSLTwo.gen 0 1 : QuantumSLTwo k q) =
        -(q : k) • QuantumSLTwo.gen 0 1 ∧
      HopfAlgebraStruct.antipode k (QuantumSLTwo.gen 1 0 : QuantumSLTwo k q) =
        -((q⁻¹ : kˣ) : k) • QuantumSLTwo.gen 1 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> change MulOpposite.unop (QuantumSLTwo.antipodeAlgHom _) = _ <;>
    simp [QuantumSLTwo.antipodeAlgHom]

/-- `S²(α₊₋) = q⁴ α₊₋` (Costantino–Lê's `q⁴`, `q²` here): `S` is not an involution.
Catalogue: qt-def-antipode-of-a-hopf-algebra-2. -/
theorem antipode_antipode_gen_zero_one (q : kˣ) :
    HopfAlgebraStruct.antipode k
        (HopfAlgebraStruct.antipode k (QuantumSLTwo.gen 0 1 : QuantumSLTwo k q)) =
      ((q : k) ^ 2) • QuantumSLTwo.gen 0 1 := by
  rw [(antipode_gen q).2.2.1, map_smul, (antipode_gen q).2.2.1, smul_smul, neg_mul_neg, sq]

variable {A : kˣ}

/-- `Σ ρ''(y₁, x₁) ρ(x₂, y₂)`-convolution: `ρ'' ∘ τ` is the convolution inverse of `ρ` on the left.
Catalogue: qt-con-mirror-co-r-matrix-of-o-q-2-sl-2. -/
theorem mirror_comm_mul (ρ : QuantumSLTwo.CoRMatrix A) :
    WithConv.toConv (lift ρ.mirror ∘ₗ (TensorProduct.comm k _ _).toLinearMap) *
      WithConv.toConv (lift ρ.r) = 1 := by
  have h : lift ρ.mirror ∘ₗ (TensorProduct.comm k _ _).toLinearMap =
      WithConv.ofConv (↑ρ.isCoquasitriangular.isUnit.unit⁻¹) :=
    TensorProduct.ext' fun x y => by
      simp [QuantumSLTwo.CoRMatrix.mirror, HopfAlgebra.IsCoquasitriangular.inv]
  rw [h, WithConv.toConv_ofConv]
  exact ρ.isCoquasitriangular.isUnit.val_inv_mul

/-- `ρ ⋆ (ρ'' ∘ τ) = ε ⊗ ε`.
Catalogue: qt-con-mirror-co-r-matrix-of-o-q-2-sl-2. -/
theorem mul_mirror_comm (ρ : QuantumSLTwo.CoRMatrix A) :
    WithConv.toConv (lift ρ.r) *
      WithConv.toConv (lift ρ.mirror ∘ₗ (TensorProduct.comm k _ _).toLinearMap) = 1 := by
  have h : lift ρ.mirror ∘ₗ (TensorProduct.comm k _ _).toLinearMap =
      WithConv.ofConv (↑ρ.isCoquasitriangular.isUnit.unit⁻¹) :=
    TensorProduct.ext' fun x y => by
      simp [QuantumSLTwo.CoRMatrix.mirror, HopfAlgebra.IsCoquasitriangular.inv]
  rw [h]
  exact ρ.isCoquasitriangular.isUnit.mul_val_inv

/-- The trivial right `k`-comodule `a ↦ a ⊗ 1`. -/
def trivialComodule (M : Type*) [AddCommGroup M] [Module k M] : RightComodule k k M where
  coact := (TensorProduct.rid k M).symm.toLinearMap
  coassoc := by ext a; simp [CommSemiring.comul_apply]
  coact_counit := by ext a; simp

variable {M : Type*} [Ring M] [Algebra k M]

/-- `(1 ⊗ x) ∗ (y ⊗ 1) = ρ(1, 1) (y ⊗ x)`: the co-R-matrix enters the braiding.
Catalogue: qt-def-braided-tensor-product-of-comodule-algebras. -/
theorem braidedMul_trivial (c : k) (x y : M) :
    RightComodule.braidedMul (c • LinearMap.mul k k) (trivialComodule M) (trivialComodule M)
      ((1 ⊗ₜ x) ⊗ₜ (y ⊗ₜ 1)) = c • (y ⊗ₜ x) := by
  simp [RightComodule.braidedMul, RightComodule.braiding, trivialComodule, smul_tmul']

/-- For `ρ = ε ⊗ ε` the braided product is the tensor product algebra.
Catalogue: qt-def-braided-tensor-product-of-comodule-algebras. -/
theorem braidedMul_one (x₁ x₂ y₁ y₂ : M) :
    RightComodule.braidedMul (LinearMap.mul k k) (trivialComodule M) (trivialComodule M)
      ((x₁ ⊗ₜ x₂) ⊗ₜ (y₁ ⊗ₜ y₂)) = (x₁ * y₁) ⊗ₜ (x₂ * y₂) := by
  simp [RightComodule.braidedMul, RightComodule.braiding, trivialComodule]

/-- On the regular comodule of `k[G]`: `Δ(g ⊗ h) = (g ⊗ h) ⊗ gh` (order `uv`).
Catalogue: qt-def-braided-tensor-product-of-comodule-algebras. -/
theorem braidedCoact_single {G : Type*} [Monoid G] (g h : G) :
    RightComodule.braidedCoact (RightComodule.self k (MonoidAlgebra k G))
        (RightComodule.self k (MonoidAlgebra k G))
        (MonoidAlgebra.single g (1 : k) ⊗ₜ MonoidAlgebra.single h (1 : k)) =
      (MonoidAlgebra.single g (1 : k) ⊗ₜ MonoidAlgebra.single h (1 : k)) ⊗ₜ
        MonoidAlgebra.single (g * h) (1 : k) := by
  simp [RightComodule.braidedCoact, RightComodule.self, MonoidAlgebra.single_mul_single]

section HorizontalStrands

open ComplementaryLemmas.StatedDiagram ThickenedOrientation
open GluedBigons (bigon)

attribute [local instance] SquareEdgeChart.fact_finrank SquareEdgeChart.fact_finrank_thick

/-- The arcs of `α_η^μ` for `k = 2`: two vertical strands of the square, from the lower side `e_l`
to the upper side `e_r`, the second one along `e_r` higher on both edges.
Catalogue: qt-def-bigon-polygon-with-two-marked-boundary-points-removed. -/
def alphaArcs : bigon.HorizontalArcs false true 2 true true where
  tangle := pair (level true) (upper_level true).ne
  index := strandIndex
  isBigon := ⟨GluedBigons.isBigon_bigon, Bool.false_ne_true⟩
  isEmpty_link := inferInstanceAs (IsEmpty Empty)
  vertical _ _ _ := rfl
  injective := injective_core _
  ends := ends_core _
  along := along_core _
  heightL i j hij := by
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    exact iff_of_true (((upper_level true).2 _).trans ((upper_level true).1 _)) rfl
  heightR i j hij := by
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    exact iff_of_true (((upper_level true).2 _).trans ((upper_level true).1 _)) rfl

/-- The arcs of `β_{η,μ}` for `k = 2`: the second strand along `e_r` is the higher one on `e_r` and
the lower one on `e_l`.
Catalogue: qt-def-bigon-polygon-with-two-marked-boundary-points-removed. -/
def betaArcs : bigon.HorizontalArcs false true 2 false true where
  tangle := pair crossed crossed_ne
  index := strandIndex
  isBigon := ⟨GluedBigons.isBigon_bigon, Bool.false_ne_true⟩
  isEmpty_link := inferInstanceAs (IsEmpty Empty)
  vertical _ _ _ := rfl
  injective := injective_core _
  ends := ends_core _
  along := along_core _
  heightL i j hij := by
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    exact iff_of_false (crossed_lt false _ _).not_gt Bool.false_ne_true
  heightR i j hij := by
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    exact iff_of_true (crossed_lt true _ _) rfl

/-- The order of `β_{η,μ}` is the positive one: both edges of the square bigon run along the
boundary orientation, and on each of them the heights go up. For `α_η^μ` this fails.
Catalogue: qt-def-bigon-polygon-with-two-marked-boundary-points-removed. -/
theorem isPositivelyOrdered_betaArcs :
    betaArcs.tangle.IsPositivelyOrdered squareOrientation ∧
      ¬alphaArcs.tangle.IsPositivelyOrdered squareOrientation := by
  constructor
  · rw [← forall_isOrderedOn_one_iff]
    refine fun e => (ordered_pair_iff_forall crossed crossed_ne e 1).2 fun c c' h => ?_
    obtain ⟨rfl, rfl⟩ := eq_of_crossed_lt h
    exact Or.inl ⟨rfl, Bool.xor_self _, Bool.not_xor_self _⟩
  · rw [← forall_isOrderedOn_one_iff]
    exact fun h => absurd ((ordered_pair_iff (upper_level true) false 1).1 (h false)) (by decide)

end HorizontalStrands

/-- (51): `S(α_{νμ}) = (C(μ)/C(ν)) α_{μ̄ν̄}` for Mathlib's antipode of `O_{q²}(SL₂)`, the
`QuantumSLTwo R (ω ^ 4)` of `q^{1/2} = ω`, with `C(ν) = C(ν̄ ν)` read off `bigonConstMatrix`
(`C(+) = -q^{-5/2}`, `C(-) = q^{-1/2}`), cleared of the unit `C(ν)`; `ν̄` is `Fin.rev`.
Catalogue: qt-def-antipode-of-a-hopf-algebra-2. -/
theorem antipode_mathlib_agreement {R : Type*} [CommRing R] (ω : Rˣ) (i j : Fin 2) :
    bigonConstMatrix R ω i.rev i •
        HopfAlgebraStruct.antipode R (QuantumSLTwo.gen i j : QuantumSLTwo R (ω ^ 4)) =
      bigonConstMatrix R ω j.rev j • (QuantumSLTwo.gen j.rev i.rev : QuantumSLTwo R (ω ^ 4)) := by
  obtain ⟨h00, h11, h01, h10⟩ := antipode_gen (k := R) (ω ^ 4)
  rw [bigonConstMatrix_eq]
  fin_cases i <;> fin_cases j
  · simp [h00]
  · simp
    rw [h01, smul_smul]
    congr 1
    rw [neg_mul_neg, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    congr 1
    group
  · simp
    rw [h10, smul_smul]
    congr 1
    rw [mul_neg, neg_inj, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    congr 1
    group
  · simp [h11]

end BigonSanity

namespace BigonSanity

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {F' : Type*} [TopologicalSpace F'] [ChartedSpace H F'] {S : ArcMarkedSurface 𝓝 F}
  {S' : ArcMarkedSurface 𝓝 F'} [FiniteDimensional ℝ E]
  [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
  [Fact (Module.finrank ℝ E = 2)]
  [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F'] [SecondCountableTopology F']
  (o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1))
  (o' : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F' × Icc (-1 : ℝ) 1))

/-- Costantino–Lê's `S̄ = (S ⊔ P₃)/(e₁ = a₁, e₂ = a₂)` (§4.7): `S.IsFusion a b S' o o'` holds
iff `a ≠ b` and `F'` is homeomorphic to Mathlib's quotient `Quot` of `F ⊔ P₃` (`P₃` the standard
`2`-simplex) by the identification `a(1 - t) ~ e₁(t)`, `b(1 - t) ~ e₂(t)`, the gluing orientation-
preserving on `S`, with edges `(A \ {a, b}) ⊔ {e}` (`e = e₃`, the third edge of `P₃`), and the edges
of both surfaces run along their boundary orientations.
⸢Orientation-preserving⸣ is the clause of `ArcMarkedSurface.IsFusion` over the smooth carrier: the
gluing after a smooth oriented cube chart of `o` is joined, through tame balls, to a smooth
oriented cube chart of `o'`.
Catalogue: qt-con-surface-obtained-by-attaching-an-ideal-triangle-with-its-two. -/
theorem isFusion_mathlib_agreement (a b : S.Edge) :
    S.IsFusion a b S' o o' ↔ S.IsPositive o ∧ S'.IsPositive o' ∧ a ≠ b ∧
      ∃ h : Quot (fun p r : F ⊕ stdSimplex ℝ (Fin 3) => ∃ u : I,
          (p = .inl (S.edge a (σ u)) ∧ r = .inr (triangleEdge 0 u)) ∨
            (p = .inl (S.edge b (σ u)) ∧ r = .inr (triangleEdge 1 u))) ≃ₜ F',
        (∀ β ∈ SkeinCube.orientedCharts o, ∃ β' ∈ SkeinCube.orientedCharts o',
          ((ContinuousMap.comp ⟨h ∘ Quot.mk _, h.continuous.comp continuous_quot_mk⟩
            ⟨Sum.inl, continuous_inl⟩).prodMap (ContinuousMap.id _)).comp β ∈
              isotopicBalls (F' × Icc (-1 : ℝ) 1) β') ∧
        ∃ e : {c // c ≠ a ∧ c ≠ b} ⊕ Unit ≃ S'.Edge,
          (∀ c t, S'.edge (e (.inl c)) t = h (Quot.mk _ (.inl (S.edge c t)))) ∧
            ∀ t, S'.edge (e (.inr ())) t = h (Quot.mk _ (.inr (triangleEdge 2 t))) := by
  constructor
  · rintro ⟨hS, hS', hab, q, hq, hker, hor, e, he₁, he₂⟩
    let g := Quot.lift q fun x y hr => (hker x y).2 (Relation.EqvGen.rel _ _ hr)
    have hg : IsHomeomorph g := isHomeomorph_iff_isQuotientMap_injective.2
      ⟨Topology.IsQuotientMap.of_comp continuous_quot_mk (continuous_quot_lift _ q.continuous)
        hq, by
        rintro ⟨x⟩ ⟨y⟩ hxy
        exact Quot.eqvGen_sound ((hker x y).1 hxy)⟩
    exact ⟨hS, hS', hab, IsHomeomorph.homeomorph g hg, hor, e, he₁, he₂⟩
  · rintro ⟨hS, hS', hab, h, hor, e, he₁, he₂⟩
    refine ⟨hS, hS', hab, ⟨h ∘ Quot.mk _, h.continuous.comp continuous_quot_mk⟩,
      h.isQuotientMap.comp isQuotientMap_quot_mk, fun x y => ?_, hor, e, he₁, he₂⟩
    change h (Quot.mk _ x) = h (Quot.mk _ y) ↔ _
    rw [h.injective.eq_iff, Quot.eq]

/-! ### The height exponent in the stated skein algebra of the strip -/

section SkeinRelation

open Skein Skein.Bigon

variable (R : Type*) [CommRing R] (ω : Rˣ)

/-- **The height exponent for two arcs with the same state on the left edge.**  In the stated
skein algebra of the strip model of the bigon, with `ω` a square root of `q`, the element of two
parallel arcs with the same state `s` on the left edge, whose heights increase with the level on
both edges, is `q ^ h(s, s) = q⁻¹` times the class of the diagram with the same states in which
the heights of the two left ends are exchanged; nothing is assumed. -/
theorem arcs_same_eq_zpow_bigonHeightExponent_smul (s : ℤˣ) (μ : Fin 2 → ℤˣ) :
    arcs R ω ![s, s] μ = (((ω ^ 2) ^ bigonHeightExponent ![s, s] : Rˣ) : R) •
      StatedSkein.mk orientation R ω (arcs.tangle (-1) ![s, s] μ) := by
  have h : bigonHeightExponent ![s, s] = -1 := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> decide
  rw [h, zpow_neg_one]
  exact Skein.BigonTest.arcs_pair_eq_smul R ω s μ

/-- **The height exponent for two arcs.**  When the stated skein algebra of the strip model of
the bigon is isomorphic to `O_{q²}(SL(2))` with the four single arcs going to the generators and
has a coproduct, the element of two parallel arcs whose states on the left edge decrease with
the level is `q ^ h(η)` times the class of the diagram with the same states in which the
heights of the two left ends are exchanged: `q⁻¹` for two equal states and `q` for the states
`+` below and `-` above, as the coefficient `2` of `n₊ n₋` gives and the coefficient `1` does
not. -/
theorem arcs_pair_eq_zpow_bigonHeightExponent_smul
    (φ : StatedSkein orientation R ω ≃ₐ[R] QuantumGroup.OqSL2 R (ω ^ 4))
    (hφ : φ (arcs R ω ![1] ![1]) = QuantumGroup.OqSL2.a ∧
      φ (arcs R ω ![1] ![-1]) = QuantumGroup.OqSL2.b ∧
      φ (arcs R ω ![-1] ![1]) = QuantumGroup.OqSL2.c ∧
      φ (arcs R ω ![-1] ![-1]) = QuantumGroup.OqSL2.d)
    (Δ : StatedSkein orientation R ω →ₐ[R] ⨂[R] _ : Fin 2, StatedSkein orientation R ω)
    (hΔ : IsCoproduct R ω Δ) (ζ₀ ζ₁ μ₀ μ₁ : ℤˣ) (h : ζ₁ ≤ ζ₀) :
    arcs R ω ![ζ₀, ζ₁] ![μ₀, μ₁] = (((ω ^ 2) ^ bigonHeightExponent ![ζ₀, ζ₁] : Rˣ) : R) •
      StatedSkein.mk orientation R ω (arcs.tangle (-1) ![ζ₀, ζ₁] ![μ₀, μ₁]) := by
  rw [Skein.BigonTest.mk_arcs_neg_one_pair R ω φ hφ Δ hΔ ζ₀ ζ₁ μ₀ μ₁ h, smul_smul]
  rcases Int.units_eq_one_or ζ₀ with rfl | rfl <;> rcases Int.units_eq_one_or ζ₁ with rfl | rfl
  · rw [bigonHeightExponent_pp, if_pos rfl, zpow_neg_one, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_smul]
  · rw [bigonHeightExponent_pm, if_neg (by decide), zpow_one, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, one_smul]
  · exact absurd h (by decide)
  · rw [bigonHeightExponent_mm, if_pos rfl, zpow_neg_one, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_smul]

end SkeinRelation

end BigonSanity


namespace BigonSanity

/-! ### The diagrams `α'` and `α''` of two strands

The square bigon with two vertical strands from its left edge `e_l`, the lower side, to its right
edge `e_r`, the upper side. -/

section SquareDiagrams

open ComplementaryLemmas.StatedDiagram ThickenedOrientation
open ArcMarkedSurface.TwoStrands (mid)
open GluedBigons (bigon statedStrand)
open SquareEdgeChart (surface)

attribute [local instance] SquareEdgeChart.fact_finrank SquareEdgeChart.fact_finrank_thick

open Classical in
/-- The state of an end is switched if its edge is chosen. -/
theorem switchStates_strands (left : Bool) (ν : Bool → Bool → ℤˣ) (P : Bool → Prop) :
    (strands left ν).switchStates P = strands left fun a e => if P e then -ν a e else ν a e := by
  refine congrArg (StatedTangle.mk _) (funext fun a : Bool => funext fun e => ?_)
  have h : (∃ b : Bool, P b ∧
      (pairArc (level left) a (mid, cond e 1 0, mid)).1 ∈ range (bigon.edge b)) ↔
      P e := by
    rw [pairArc_end]
    constructor
    · rintro ⟨b, hb, t, ht⟩
      obtain rfl : b = e := congrArg Prod.fst (bigon.injective (a₁ := (b, t)) (a₂ := (e, _)) ht)
      exact hb
    · exact fun hb => ⟨e, hb, _, rfl⟩
  by_cases hb : P e
  · exact (if_pos (h.2 hb)).trans (if_pos hb).symm
  · exact (if_neg fun h' => hb (h.1 h')).trans (if_neg hb).symm

/-- The antipode diagram of two strands: the strands change places, each is run backwards, the
states are switched, and the strand over `x = -1/2` is again the higher one.
Catalogue: qt-con-the-diagrams-and-used-to-define-counit-and-antipode. -/
theorem isAntipodeDiagram_strands (ν : Bool → Bool → ℤˣ) :
    (strands true ν).IsAntipodeDiagram halfTurn false true (turned true fun a e => -ν a e) := by
  refine ⟨⟨GluedBigons.isBigon_bigon, Bool.false_ne_true, rfl, rfl⟩,
    ⟨(ordered_pair_iff (upper_level true) true 1).2 rfl,
      (ordered_pair_iff (upper_level true) false (-1)).2 rfl⟩,
    ⟨(ordered_pair_iff (upper_slid false) true 1).2 rfl,
      (ordered_pair_iff (upper_slid false) false (-1)).2 rfl⟩,
    tiltHomeo, fun _ => rfl, tiltHomeo_lt, ?_⟩
  have h : ((strands true ν).switchStates fun _ => True) = strands true fun a e => -ν a e :=
    (switchStates_strands true ν fun _ => True).trans (congrArg (strands true)
      (funext fun _ => funext fun _ => if_pos trivial))
  have key := image_turned true fun a e => -ν a e
  rw [← h] at key
  exact key

/-- The counit diagram of two strands: two arcs in the monogon, one inside the other. The states of
the ends from `e_r` are switched, and the heights go up against the boundary orientation.
Catalogue: qt-con-the-diagrams-and-used-to-define-counit-and-antipode. -/
theorem isCounitDiagram_strands (ν : Bool → Bool → ℤˣ) :
    (strands true ν).IsCounitDiagram fold false true
      (folded true fun a e => cond e (-ν a e) (ν a e)) := by
  refine ⟨⟨GluedBigons.isBigon_bigon, Bool.false_ne_true, isPuncturedMonogon_surface⟩,
    ⟨(ordered_pair_iff (upper_level true) true 1).2 rfl,
      (ordered_pair_iff (upper_level true) false (-1)).2 rfl⟩,
    fun _ _ hx _ hy _ _ h => (exists_edgeChart_iff (-1)).2 (Or.inr ⟨rfl, edgeLT_folded hx hy h⟩),
    tiltHomeo, fun _ => rfl, tiltHomeo_lt, ?_⟩
  have h : (strands true ν).switchStates (· = true) =
      strands true fun a e => cond e (-ν a e) (ν a e) :=
    (switchStates_strands true ν (· = true)).trans (congrArg (strands true)
      (funext fun a => funext fun e => by cases e <;> simp))
  have key := image_folded true fun a e => cond e (-ν a e) (ν a e)
  rw [← h] at key
  exact key

/-- **The height order belongs to the diagram.** If the strand over `x = 1/2` is the higher one, the
tangle has no antipode diagram, although its projection and its states are the same.
Catalogue: qt-con-the-diagrams-and-used-to-define-counit-and-antipode. -/
theorem not_isAntipodeDiagram_strands (ν : Bool → Bool → ℤˣ) (L' : bigon.StatedTangle) :
    ¬(strands false ν).IsAntipodeDiagram halfTurn false true L' := fun h =>
  absurd ((ordered_pair_iff (upper_level false) true 1).1 h.2.1.1) (by decide)

/-- If the strand over `x = 1/2` is the higher one, the tangle has no counit diagram.
Catalogue: qt-con-the-diagrams-and-used-to-define-counit-and-antipode. -/
theorem not_isCounitDiagram_strands (ν : Bool → Bool → ℤˣ) (L' : surface.StatedTangle) :
    ¬(strands false ν).IsCounitDiagram fold false true L' := fun h =>
  absurd ((ordered_pair_iff (upper_level false) true 1).1 h.2.1.1) (by decide)

/-- The antipode diagram of the arc `α_{ij}` is `α_{j̄ī}`, as in (52).
Catalogue: qt-con-the-diagrams-and-used-to-define-counit-and-antipode. -/
theorem isAntipodeDiagram_statedStrand (i j : ℤˣ) :
    (statedStrand false i j).IsAntipodeDiagram halfTurn false true
      (statedStrand false (-j) (-i)) := by
  have hord : ∀ (k l : ℤˣ) (b : Bool) (d : ℤˣ),
      IsOrderedOn squareOrientation b d (statedStrand false k l).toTangle := by
    rintro k l b d _ ⟨a, e, rfl⟩ _ ⟨a', e', rfl⟩ - - h
    exact absurd h (lt_irrefl _)
  refine ⟨⟨GluedBigons.isBigon_bigon, Bool.false_ne_true, rfl, rfl⟩, ⟨hord _ _ _ _, hord _ _ _ _⟩,
    ⟨hord _ _ _ _, hord _ _ _ _⟩, Homeomorph.refl _, fun _ => rfl, fun _ _ _ h => h, ?_⟩
  have h1 : IsEmpty ((statedStrand false i j).switchStates fun _ => True).link.ι :=
    inferInstanceAs (IsEmpty Empty)
  have h2 : IsEmpty (statedStrand false (-j) (-i)).link.ι := inferInstanceAs (IsEmpty Empty)
  refine image_of_arcs (fun x => (turn x.1, x.2)) _ _ (Equiv.refl Unit) true (fun a s t => ?_)
    fun a b => ?_
  · refine Prod.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) rfl
    · change ((1 / 2 : ℝ) - 1 / 2) / 4 + 0 = -(((1 / 2 : ℝ) - 1 / 2) / 4 + 0)
      norm_num
    · change 2 * (1 - (t : ℝ)) - 1 = -(2 * t - 1)
      ring
  · refine Eq.trans ?_ (switchStates_true_state (statedStrand false i j) a b).symm
    cases b <;> rfl

end SquareDiagrams

end BigonSanity

end
