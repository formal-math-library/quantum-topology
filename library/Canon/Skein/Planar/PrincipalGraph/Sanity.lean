import Canon.Skein.Planar.PrincipalGraph
import Mathlib.Algebra.Module.PUnit
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.RealDeriv

open Set Metric PlanarAlgebra

noncomputable section

namespace PlanarAlgebra

namespace PrincipalGraphTest

variable (K : Type*) [Field K]

/-- The zero planar algebra: every space `Unit`, every `Z(T)` zero. Test datum. -/
def zeroPA : PlanarAlgebra K (fun _ => Unit) where
  Z _ := 0
  Z_equiv := by intros; exact heq_of_eq (Subsingleton.elim _ _)
  Z_renumber := by intros; exact heq_of_eq (Subsingleton.elim _ _)
  Z_comp := by intros; exact heq_of_eq (Subsingleton.elim _ _)
  Z_id := by intros; exact heq_of_eq (Subsingleton.elim _ _)

/-- The empty curve system. Test datum. -/
def emptyCurves : CurveSystem where
  m := 0
  l := 0
  curve s := s.elim Fin.elim0 Fin.elim0
  smooth s := s.elim Fin.elim0 Fin.elim0
  regular s := s.elim Fin.elim0 Fin.elim0
  injOn_arc a := a.elim0
  periodic c := c.elim0
  injOn_loop c := c.elim0
  disjoint s := s.elim Fin.elim0 Fin.elim0

/-- The radius segment `t ↦ t` from `0` to `1`, as a one-arc curve system. Test datum. -/
def radius : CurveSystem where
  m := 1
  l := 0
  curve _ := Complex.ofRealCLM
  smooth _ := Complex.ofRealCLM.contDiff
  regular _ t := by rw [ContinuousLinearMap.deriv]; simp
  injOn_arc _ := Complex.ofReal_injective.injOn
  periodic c := c.elim0
  injOn_loop c := c.elim0
  disjoint s s' h := by
    rcases s with a | c
    · rcases s' with a' | c'
      · exact absurd (congrArg Sum.inl (Subsingleton.elim a a')) h
      · exact c'.elim0
    · exact c.elim0

/-- The empty family of distinguished curves in `T`. Test datum. -/
def emptyDistinguished (T : PlanarTangle) : T.DistinguishedCurves where
  curves := emptyCurves
  ends x := x.1.elim0
  interior := by
    intro z hz
    obtain ⟨s, -⟩ := mem_iUnion.1 hz.1
    exact s.elim Fin.elim0 Fin.elim0
  finite := by
    refine Set.Finite.subset (Set.finite_empty) fun z hz => ?_
    obtain ⟨s, -⟩ := mem_iUnion.1 hz.1
    exact s.elim Fin.elim0 Fin.elim0
  transversal s := s.elim Fin.elim0 Fin.elim0

end PrincipalGraphTest

open PrincipalGraphTest

variable {K : Type*} [Field K] {V : Colour → Type*} [∀ c, AddCommGroup (V c)]
  [∀ c, Module K (V c)]

/-- No edges join two vertices of the same level: the principal graph is bipartite by level.
Catalogue: qt-def-principal-graph. -/
theorem principalGraphOf_same_level (P : PlanarAlgebra K V) (j : ℕ)
    (M : ∀ k, Set (V (Colour.ofNat k))) (k : ℕ) (p q : M k) :
    P.principalGraphOf j M ⟨k, p⟩ ⟨k, q⟩ = 0 := by
  simp [principalGraphOf]

/-- The edge-multiplicity matrix is symmetric (edges are unoriented).
Catalogue: qt-def-principal-graph. -/
theorem principalGraphOf_isSymm (P : PlanarAlgebra K V) (j : ℕ)
    (M : ∀ k, Set (V (Colour.ofNat k))) : (P.principalGraphOf j M).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, principalGraphOf]
  split_ifs <;> first | rfl | omega

/-- `0` is never a minimal idempotent.
Catalogue: qt-def-principal-graph. -/
theorem not_isMinimalIdempotent_zero (P : PlanarAlgebra K V) (j k : ℕ) :
    ¬P.IsMinimalIdempotent j k 0 :=
  fun h => h.2.1 rfl

/-- The dual principal graph has no edges at level `0`: the tower `P_{1,k}` starts at `k = 1`.
Catalogue: qt-def-dual-principal-graph. -/
theorem dualPrincipalGraph_level_zero (P : PlanarAlgebra K V)
    (M : ∀ k, Set (V (Colour.ofNat k))) (p : M 0) (b : Σ k, M k) :
    P.dualPrincipalGraph M ⟨0, p⟩ b = 0 := by
  obtain ⟨k, q⟩ := b
  dsimp only [dualPrincipalGraph, principalGraphOf]
  split_ifs with h1 h2
  · rw [cornerSpace, if_neg (by omega)]
    exact Module.finrank_zero_of_subsingleton
  · simp at h2
  · rfl

theorem PrincipalGraphTest.eq_zero_of_heq_zero {c d : Colour} (h : c = d) (a : V c) :
    a ≍ (0 : V d) → a = 0 := by
  subst h; exact eq_of_heq

/-- `B_0 = 0` in `P_m` for `m ≥ 1`: every string carries the label, so every value vanishes.
Catalogue: qt-con-the-subalgebra-b-p. -/
theorem fixedLabelTemperleyLieb_zero (P : PlanarAlgebra K V) (m : ℕ) (hm : 1 ≤ m) :
    P.fixedLabelTemperleyLieb 0 m = ⊥ := by
  refine eq_bot_iff.2 (Submodule.span_le.2 ?_)
  rintro v ⟨T, S, x, hT0, hTc, hS0, hD, hx, hv⟩
  obtain ⟨hn, -⟩ := hD
  have hne : (T.diagram.marks 0).Nonempty := by
    rw [← Finset.card_pos, T.diagram.card_marks]; omega
  obtain ⟨q, hq⟩ := hne
  obtain ⟨e, -, -⟩ := T.diagram.ends.surjOn ⟨0, hq⟩
  have hpos : 0 < S.diagram.n := by have := e.1.2; omega
  have hz : P.Z S x = 0 :=
    (P.Z S).map_coord_zero ⟨0, hpos⟩ (eq_zero_of_heq_zero (hx _).1 _ (hx _).2)
  rw [hz] at hv
  simp [eq_zero_of_heq_zero hS0.symm v hv.symm]

/-- A planar algebra homomorphism `f` carries `B_p` into `B_{f p}`.
Catalogue: qt-con-the-subalgebra-b-p. -/
theorem map_fixedLabelTemperleyLieb_le {W : Colour → Type*} [∀ c, AddCommGroup (W c)]
    [∀ c, Module K (W c)] (P : PlanarAlgebra K V) (Q : PlanarAlgebra K W) (f : Hom P Q)
    (p : V (.pos 0)) (m : ℕ) :
    (P.fixedLabelTemperleyLieb p m).map (f.toFun _) ≤
      Q.fixedLabelTemperleyLieb (f.toFun _ p) m := by
  have key : ∀ {c d : Colour} (h : c = d) (a : V c) (b : V d), a ≍ b →
      f.toFun c a ≍ f.toFun d b := by
    intro c d h a b hab; subst h; cases eq_of_heq hab; rfl
  rw [fixedLabelTemperleyLieb, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨v, ⟨T, S, x, hT0, hTc, hS0, hD, hx, hv⟩, rfl⟩
  refine Submodule.subset_span ⟨T, S, fun i => f.toFun _ (x i), hT0, hTc, hS0, hD,
    fun i => ⟨(hx i).1, key (hx i).1 _ _ (hx i).2⟩, ?_⟩
  rw [f.map_Z]
  exact key hS0 _ _ hv

/-- A planar tangle has `∑ᵢ kᵢ` arcs: each of its `2 ∑ᵢ kᵢ` marks is the end of one string. -/
theorem PrincipalGraphTest.arcs_eq_sum_colour (T : PlanarTangle) :
    T.diagram.curves.m = ∑ i, T.diagram.colour i := by
  classical
  set D := T.diagram
  have hsub : ∀ i, (↑(D.marks i) : Set ℂ) ⊆ D.disc i := fun i =>
    (D.marks_sub i).trans (image_mono sphere_subset_closedBall)
  have h0 : (↑(D.marks 0) : Set ℂ) ⊆ sphere 0 1 := by simpa [D.chart_zero] using D.marks_sub 0
  have hout : ∀ b : Fin D.n, Disjoint (sphere (0 : ℂ) 1) (D.disc b.succ) := fun b =>
    Disjoint.mono_right (D.inside b) sphere_disjoint_ball
  have hdisj : ∀ i j, i ≠ j → Disjoint (D.marks i) (D.marks j) := by
    intro i j hij
    rw [← Finset.disjoint_coe]
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨a, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨b, rfl⟩
    · exact absurd rfl hij
    · exact Disjoint.mono h0 (hsub _) (hout b)
    · exact Disjoint.mono (hsub _) h0 (hout a).symm
    · exact Disjoint.mono (hsub _) (hsub _) (D.disjoint fun h => hij (congrArg Fin.succ h))
  have h1 : {p | ∃ i, p ∈ D.marks i} = ↑(Finset.univ.biUnion D.marks) := by ext p; simp
  have h3 := D.ends.injOn.ncard_image
  rw [D.ends.image_eq, h1, ncard_coe_finset, Finset.card_biUnion fun i _ j _ h => hdisj i j h,
    ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool] at h3
  simp only [D.card_marks, ← Finset.mul_sum] at h3
  omega

/-- `T̃` has `T`'s arcs plus one new arc per disc (the vertical line at `∂D₀`, the short curve at
each internal box): `m(T̃) = m(T) + n(T) + 1`.
Catalogue: qt-con-the-tangle-t-dual-to-a-tangle-t. -/
theorem PlanarTangle.IsDual.curves_m_eq {T S : PlanarTangle} (h : T.IsDual S) :
    S.diagram.curves.m = T.diagram.curves.m + T.diagram.n + 1 := by
  obtain ⟨T', ⟨φ, -, -, hTn, hc, -⟩, hn, -, -, -, h⟩ := h
  have e : S.diagram.n + 1 = T.diagram.n + 1 := by omega
  have hS : ∀ j, S.diagram.colour j = T.diagram.colour (Fin.cast e j) + 1 := fun j => by
    have e' : S.diagram.n + 1 = T'.diagram.n + 1 := by omega
    rw [(h (Fin.cast e' j) 0 j 0 rfl rfl).2.1, (hc (Fin.cast e j) (Fin.cast e' j) rfl).2.1]
  rw [arcs_eq_sum_colour S, arcs_eq_sum_colour T]
  simp only [hS, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]
  rw [Fin.sum_congr' T.diagram.colour e]
  omega

/-- The closure of a starred interval lies on the circle `∂Dⱼ` carrying it. -/
theorem PrincipalGraphTest.closure_star_subset (S : PlanarTangle) (j : Fin (S.diagram.n + 1)) :
    closure (S.star j) ⊆ S.diagram.chart j '' sphere 0 1 := by
  refine closure_minimal ?_
    ((isCompact_sphere 0 1).image (S.diagram.chart j).continuous).isClosed
  by_cases hc : S.diagram.colour j = 0
  · rw [S.star_zero j hc]
    exact empty_subset _
  · obtain ⟨z, -, hz⟩ := (S.star_spec j hc).1
    rw [hz]
    exact (connectedComponentIn_subset _ _).trans sdiff_subset

/-- The regions miss the internal discs. -/
theorem PrincipalGraphTest.disjoint_complement_disc (S : PlanarTangle) (b : Fin S.diagram.n) :
    Disjoint S.diagram.complement (S.diagram.disc b.succ) :=
  disjoint_sdiff_left.mono_right (subset_union_of_subset_right
    (subset_iUnion (fun i : Fin S.diagram.n => S.diagram.disc i.succ) b) _)

/-- The starred region of `T̃` at `∂D₀` is the bigon cut off by the new outer arc: its closure
meets no internal disc. This holds also for outer colour `0`, where no starred interval of `T`
places the arc (an arc along the non-starred side, or a collar whose hole is an internal disc,
puts an internal disc on the closure of the starred region).
Catalogue: qt-con-the-tangle-t-dual-to-a-tangle-t. -/
theorem PlanarTangle.IsDual.star_region_zero_closure_disjoint {T S : PlanarTangle}
    (h : T.IsDual S) :
    ∃ x ∈ S.diagram.complement, S.star 0 ⊆ closure (connectedComponentIn S.diagram.complement x) ∧
      ∀ b : Fin S.diagram.n,
        Disjoint (closure (connectedComponentIn S.diagram.complement x))
          (S.diagram.disc b.succ) := by
  obtain ⟨T', -, hn, -, -, -, h⟩ := h
  obtain ⟨-, -, -, -, -, e, r, -, -, -, -, he, ⟨x, hx, hstar, -, hfr⟩, hcoll, -⟩ :=
    h 0 0 0 0 rfl rfl
  refine ⟨x, hx, hstar, fun b => ?_⟩
  rw [closure_eq_self_union_frontier, disjoint_union_left]
  refine ⟨(disjoint_complement_disc S b).mono_left (connectedComponentIn_subset _ _),
    Disjoint.mono_left hfr (disjoint_union_left.2 ⟨?_, ?_⟩)⟩
  · refine Disjoint.mono_left (closure_star_subset S 0) ?_
    rw [S.diagram.chart_zero]
    refine Disjoint.mono_left ?_ (Disjoint.mono_right (S.diagram.inside b) sphere_disjoint_ball)
    rintro _ ⟨w, hw, rfl⟩
    exact hw
  · rw [(h (Fin.cast hn b).succ 0 b.succ 0 rfl rfl).1]
    exact Disjoint.mono_left he (hcoll (Fin.cast hn b) (Fin.succ_ne_zero _))

/-- At every disc `Dⱼ` of `T̃` (internal boxes included), the closure of the starred region
meets no string of `T̃` other than the new arc, away from `∂Dⱼ`: the region is the bigon cut off
by the short curve, not a region also bounded by strings of `T` or by the other new arcs.
Catalogue: qt-con-the-tangle-t-dual-to-a-tangle-t. -/
theorem PlanarTangle.IsDual.star_region_closure_strings {T S : PlanarTangle} (h : T.IsDual S)
    (j : Fin (S.diagram.n + 1)) :
    ∃ (e : Fin S.diagram.curves.m) (x : ℂ), x ∈ S.diagram.complement ∧
      S.star j ⊆ closure (connectedComponentIn S.diagram.complement x) ∧
      closure (connectedComponentIn S.diagram.complement x) ∩ S.diagram.curves.support ⊆
        S.strings (.inl e) ∪ S.diagram.chart j '' sphere 0 1 := by
  obtain ⟨T', -, hn, -, -, -, h⟩ := h
  have hn' : S.diagram.n + 1 = T'.diagram.n + 1 := by omega
  obtain ⟨-, -, -, -, -, e, r, -, -, -, -, -, ⟨x, hx, hstar, -, hfr⟩, -⟩ :=
    h (Fin.cast hn' j) 0 j 0 rfl rfl
  refine ⟨e, x, hx, hstar, fun z ⟨hz, hs⟩ => ?_⟩
  rw [closure_eq_self_union_frontier] at hz
  rcases hz with hz | hz
  · exact absurd (Or.inl hs) (connectedComponentIn_subset _ _ hz).2
  · rcases hfr hz with hz | hz
    · exact Or.inr (closure_star_subset S j hz)
    · exact Or.inl hz

/-- No tangle is its own dual: `T̃` has one more string than `T`.
Catalogue: qt-con-the-tangle-t-dual-to-a-tangle-t. -/
theorem PlanarTangle.not_isDual_self (T : PlanarTangle) : ¬T.IsDual T := fun h => by
  have := h.curves_m_eq
  omega

/-- Every tangle carries the empty family of distinguished curves.
Catalogue: qt-def-distinguished-curve-in-a-labelled-tangle. -/
theorem PlanarTangle.distinguishedCurves_nonempty (T : PlanarTangle) :
    Nonempty T.DistinguishedCurves :=
  ⟨emptyDistinguished T⟩

/-- The radius from the centre is not a distinguished curve: its end `0` is not on `∂D₀`.
Catalogue: qt-def-distinguished-curve-in-a-labelled-tangle. -/
theorem PlanarTangle.not_distinguished_radius (T : PlanarTangle) :
    ¬∃ D : T.DistinguishedCurves, D.curves = radius := by
  have key : ∀ C : CurveSystem, (∀ x, C.endpoint x ∈ sphere (0 : ℂ) 1 \ ↑(T.diagram.marks 0)) →
      C ≠ radius := by
    rintro C hends rfl
    have h := hends (⟨0, Nat.one_pos⟩, false)
    simp [CurveSystem.endpoint, radius] at h
  exact fun ⟨D, hD⟩ => key D.curves D.ends hD

omit [∀ c, AddCommGroup (V c)] [∀ c, Module K (V c)] in
/-- With no distinguished curves the honest tangle has no new discs.
Catalogue: qt-con-honest-tangle-associated-to-a-distinguished-curve-tangle-and. -/
theorem PlanarTangle.IsHonest.n_eq_of_empty {T S : PlanarTangle} (D : T.DistinguishedCurves)
    (hm : D.curves.m = 0) (hl : D.curves.l = 0)
    {w : ℂ} {x : ∀ i : Fin T.diagram.n, V (T.discColour i.succ)} {u u' : V (.pos 1)}
    {y : ∀ i : Fin S.diagram.n, V (S.discColour i.succ)} (h : T.IsHonest D w x u u' S y) :
    S.diagram.n = T.diagram.n := by
  have he : D.curves.support = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
    obtain ⟨s, -⟩ := mem_iUnion.1 hz
    rcases s with a | c
    · exact absurd a.2 (by omega)
    · exact absurd c.2 (by omega)
  have := h.1
  simp only [he, empty_inter, ncard_empty, add_zero] at this
  exact this

/-- The ends of the arcs of a curve system are pairwise distinct. -/
theorem PrincipalGraphTest.endpoint_injective (C : CurveSystem) :
    Function.Injective C.endpoint := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  simp only [CurveSystem.endpoint] at h
  have hmem : ∀ c : Bool, (bif c then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := by
    intro c; cases c <;> simp
  by_cases ha : a = a'
  · subst ha
    have := C.injOn_arc a (hmem b) (hmem b') h
    cases b <;> cases b' <;> simp_all
  · exact absurd (C.disjoint (fun e => ha (Sum.inl_injective e)))
      (not_disjoint_iff.2 ⟨_, ⟨_, hmem b, rfl⟩, ⟨_, hmem b', h.symm⟩⟩)

omit [∀ c, AddCommGroup (V c)] [∀ c, Module K (V c)] in
/-- Counting arcs: each end of `D` is a new mark of `∂D₀` and each crossing a new `2`-box, so the
honest tangle has `m(T) + m(D) + 2 · #(D ∩ strings)` arcs.
Catalogue: qt-con-honest-tangle-associated-to-a-distinguished-curve-tangle-and. -/
theorem PlanarTangle.IsHonest.curves_m_eq {T S : PlanarTangle} {D : T.DistinguishedCurves}
    {w : ℂ} {x : ∀ i : Fin T.diagram.n, V (T.discColour i.succ)} {u u' : V (.pos 1)}
    {y : ∀ i : Fin S.diagram.n, V (S.discColour i.succ)} (h : T.IsHonest D w x u u' S y) :
    S.diagram.curves.m = T.diagram.curves.m + D.curves.m +
      2 * (D.curves.support ∩ T.diagram.curves.support).ncard := by
  classical
  dsimp only [IsHonest] at h
  obtain ⟨hn, -, -, -, -, hm0, -, hdisc, -, hnew⟩ := h
  set X := D.curves.support ∩ T.diagram.curves.support
  have h0 : S.diagram.colour 0 = T.diagram.colour 0 + D.curves.m := by
    have hd : Disjoint (↑(T.diagram.marks 0) : Set ℂ) (range D.curves.endpoint) :=
      Set.disjoint_right.2 fun _ ⟨z, hz⟩ => hz ▸ (D.ends z).2
    have h1 := congrArg Set.ncard hm0
    rw [ncard_coe_finset, ncard_union_eq hd (Finset.finite_toSet _) (Set.finite_range _),
      ncard_coe_finset, ncard_range_of_injective (endpoint_injective _), Nat.card_eq_fintype_card,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, S.diagram.card_marks,
      T.diagram.card_marks] at h1
    omega
  have key : ∀ {n : ℕ} (f : Fin n → ℕ),
      ∑ j, f j = ∑ k ∈ Finset.range n, if h : k < n then f ⟨k, h⟩ else 0 := by
    intro n f
    rw [← Fin.sum_univ_eq_sum_range (fun k => if h : k < n then f ⟨k, h⟩ else 0) n]
    exact Finset.sum_congr rfl fun j _ => by simp [j.2]
  have hS : ∑ j : Fin S.diagram.n, S.diagram.colour j.succ =
      ∑ i : Fin T.diagram.n, T.diagram.colour i.succ + X.ncard * 2 := by
    rw [key (fun j => S.diagram.colour j.succ), key (fun i => T.diagram.colour i.succ),
      show Finset.range S.diagram.n = Finset.range (T.diagram.n + X.ncard) by rw [hn],
      Finset.sum_range_add]
    congr 1
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk : k < T.diagram.n := Finset.mem_range.1 hk
      rw [dif_pos (by omega), dif_pos hk]
      exact (hdisc ⟨k + 1, by omega⟩ ⟨k + 1, by omega⟩ (Fin.succ_ne_zero ⟨k, hk⟩) rfl).2.1
    · rw [Finset.sum_congr rfl (g := fun _ => 2) fun k hk => ?_, Finset.sum_const,
        Finset.card_range, smul_eq_mul]
      have hk : k < X.ncard := Finset.mem_range.1 hk
      rw [dif_pos (by omega)]
      exact (hnew ⟨T.diagram.n + k, by omega⟩ (Nat.le_add_right _ _)).1
  rw [arcs_eq_sum_colour S, arcs_eq_sum_colour T, Fin.sum_univ_succ, Fin.sum_univ_succ, h0, hS]
  ring

omit [∀ c, AddCommGroup (V c)] [∀ c, Module K (V c)] in
/-- With no distinguished curves, `T` with inputs `x` is an honest tangle of itself, for any outer
`*` position `w` on `∂D₀` off the marks of `T` (in `T`'s starred interval when `k₀ ≠ 0`).
Catalogue: qt-con-honest-tangle-associated-to-a-distinguished-curve-tangle-and. -/
theorem PlanarTangle.isHonest_empty_self (T : PlanarTangle) (w : ℂ)
    (hw : w ∈ sphere (0 : ℂ) 1 \ ↑(T.diagram.marks 0)) (hw0 : T.diagram.colour 0 ≠ 0 → w ∈ T.star 0)
    (x : ∀ i : Fin T.diagram.n, V (T.discColour i.succ)) (u u' : V (.pos 1)) :
    T.IsHonest (emptyDistinguished T) w x u u' T x := by
  have hs : (emptyDistinguished T).curves.support = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
    obtain ⟨s, -⟩ := mem_iUnion.1 hz
    exact s.elim Fin.elim0 Fin.elim0
  have hr : range (emptyDistinguished T).curves.endpoint = ∅ :=
    range_eq_empty_iff.2 ⟨fun z => z.1.elim0⟩
  have hstar : T.diagram.colour 0 ≠ 0 →
      T.star 0 = connectedComponentIn (sphere (0 : ℂ) 1 \ ↑(T.diagram.marks 0)) w := by
    intro h0
    obtain ⟨⟨z, -, hz⟩, -⟩ := T.star_spec 0 h0
    rw [T.diagram.chart_zero, Homeomorph.refl_apply, image_id] at hz
    rw [hz, connectedComponentIn_eq (hz ▸ hw0 h0)]
  dsimp only [IsHonest]
  refine ⟨by simp [hs], by simpa only [hr, union_empty] using hw, Iff.rfl, hw0, hstar,
    by simp [hr], by simp [hs], ?_, ?_, ?_⟩
  · intro i j _ hij
    obtain rfl : i = j := Fin.ext hij
    exact ⟨rfl, rfl, rfl, rfl⟩
  · intro i i' h
    obtain rfl : i = i' := Fin.ext h
    rfl
  · intro i hi
    exact absurd i.2 (not_lt.2 hi)

omit [∀ c, AddCommGroup (V c)] [∀ c, Module K (V c)] in
/-- The honest tangle has the shading of `T` at `∂D₀`; in particular, with no distinguished
curves the black blank `0`-tangle is not an honest tangle of the white one.
Catalogue: qt-con-honest-tangle-associated-to-a-distinguished-curve-tangle-and. -/
theorem PlanarTangle.IsHonest.isOuterBlack_iff {T S : PlanarTangle} {D : T.DistinguishedCurves}
    {w : ℂ} {x : ∀ i : Fin T.diagram.n, V (T.discColour i.succ)} {u u' : V (.pos 1)}
    {y : ∀ i : Fin S.diagram.n, V (S.discColour i.succ)} (h : T.IsHonest D w x u u' S y) :
    S.IsOuterBlack ↔ T.IsOuterBlack :=
  h.2.2.1

omit [∀ c, AddCommGroup (V c)] [∀ c, Module K (V c)] in
/-- The outer `*` datum `w` lies in the starred interval of `∂D₀` of the honest tangle (when its
outer colour is nonzero).
Catalogue: qt-con-honest-tangle-associated-to-a-distinguished-curve-tangle-and. -/
theorem PlanarTangle.IsHonest.mem_star_zero {T S : PlanarTangle} {D : T.DistinguishedCurves}
    {w : ℂ} {x : ∀ i : Fin T.diagram.n, V (T.discColour i.succ)} {u u' : V (.pos 1)}
    {y : ∀ i : Fin S.diagram.n, V (S.discColour i.succ)} (h : T.IsHonest D w x u u' S y)
    (h0 : S.diagram.colour 0 ≠ 0) : w ∈ S.star 0 := by
  dsimp only [IsHonest] at h
  obtain ⟨-, hw, -, -, hstar, hm0, -⟩ := h
  rw [hstar h0]
  exact mem_connectedComponentIn ⟨hw.1, by rw [hm0]; exact hw.2⟩

/-- A closed curve (period `1`, injective on `[0, 1)`) does not lie inside an embedded arc. -/
theorem PrincipalGraphTest.loop_image_not_subset_arc {γ α : ℝ → ℂ} (hγ : Continuous γ)
    (hp : Function.Periodic γ 1) (hi : InjOn γ (Ico 0 1)) (hα : Continuous α)
    (ha : InjOn α (Icc 0 1)) : ¬γ '' Icc 0 1 ⊆ α '' Icc 0 1 := by
  intro hsub
  let αr : Icc (0 : ℝ) 1 → ℂ := fun t => α t
  have hαr : Topology.IsClosedEmbedding αr :=
    (hα.comp continuous_subtype_val).isClosedEmbedding fun s t h => Subtype.ext (ha s.2 t.2 h)
  have hex : ∀ t : Icc (0 : ℝ) 1, ∃ s : Icc (0 : ℝ) 1, αr s = γ t := fun t => by
    obtain ⟨s, hs, e⟩ := hsub ⟨t, t.2, rfl⟩
    exact ⟨⟨s, hs⟩, e⟩
  choose φ hφ using hex
  have hφc : Continuous φ := by
    rw [hαr.isEmbedding.continuous_iff, show αr ∘ φ = fun t : Icc (0 : ℝ) 1 => γ t from funext hφ]
    exact hγ.comp continuous_subtype_val
  let g : ℝ → ℝ := IccExtend zero_le_one fun t => (φ t : ℝ)
  have hg : Continuous g := continuous_IccExtend_iff.2 (continuous_subtype_val.comp hφc)
  have hgγ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, g t = g t' → γ t = γ t' := by
    intro t ht t' ht' e
    simp only [g, IccExtend_of_mem _ _ ht, IccExtend_of_mem _ _ ht'] at e
    rw [← hφ ⟨t, ht⟩, ← hφ ⟨t', ht'⟩, Subtype.ext e]
  have h01 : g 0 = g 1 := by
    have hm0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hm1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    simp only [g, IccExtend_of_mem _ _ hm0, IccExtend_of_mem _ _ hm1]
    refine congrArg Subtype.val (hαr.injective ?_)
    rw [hφ, hφ]
    simpa using (hp 0).symm
  have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hne : g (1 / 2) ≠ g 0 := fun e => by
    have := hi ⟨by norm_num, by norm_num⟩ ⟨le_rfl, zero_lt_one⟩
      (hgγ _ hh 0 ⟨le_rfl, zero_le_one⟩ e)
    norm_num at this
  set v := (g 0 + g (1 / 2)) / 2 with hvdef
  have hv : v ∈ uIcc (g 0) (g (1 / 2)) := by
    rcases le_total (g 0) (g (1 / 2)) with h | h
    · rw [uIcc_of_le h]; constructor <;> linarith [hvdef]
    · rw [uIcc_of_ge h]; constructor <;> linarith [hvdef]
  have hv' : v ∈ uIcc (g (1 / 2)) (g 1) := by rw [← h01, uIcc_comm]; exact hv
  have hv0 : v ≠ g 0 := fun e => hne (by linarith [hvdef])
  have hvh : v ≠ g (1 / 2) := fun e => hne (by linarith [hvdef])
  obtain ⟨t₁, ht₁, e₁⟩ := intermediate_value_uIcc hg.continuousOn hv
  obtain ⟨t₂, ht₂, e₂⟩ := intermediate_value_uIcc hg.continuousOn hv'
  rw [uIcc_of_le (by norm_num)] at ht₁ ht₂
  have h₁ : t₁ < 1 / 2 := lt_of_le_of_ne ht₁.2 fun e => hvh (e ▸ e₁.symm)
  have h₂ : t₂ < 1 := lt_of_le_of_ne ht₂.2 fun e => hv0 (h01 ▸ e ▸ e₂.symm)
  have := hi ⟨ht₁.1, by linarith⟩ ⟨by linarith [ht₂.1], h₂⟩
    (hgγ _ ⟨ht₁.1, by linarith⟩ _ ⟨by linarith [ht₂.1], h₂.le⟩ (e₁.trans e₂.symm))
  linarith [ht₂.1]

/-- A nonempty preconnected set covered by finitely many closed sets, pairwise disjoint on it,
lies in one of them. -/
theorem PrincipalGraphTest.exists_subset_of_isPreconnected {ι : Type*} [Finite ι] {s : Set ℂ}
    (F : ι → Set ℂ) (hs : IsPreconnected s) (hne : s.Nonempty) (hF : ∀ i, IsClosed (F i))
    (hcov : s ⊆ ⋃ i, F i) (hd : ∀ i j, i ≠ j → ∀ z ∈ s, z ∈ F i → z ∉ F j) :
    ∃ i, s ⊆ F i := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hx)
  refine ⟨i, ((isPreconnected_iff_subset_of_disjoint_closed.1 hs) (F i)
    (⋃ j : {j // j ≠ i}, F j) (hF i) (isClosed_iUnion_of_finite fun j => hF j) ?_ ?_).resolve_right
    fun h => ?_⟩
  · intro z hz
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov hz)
    by_cases e : k = i
    · exact Or.inl (e ▸ hk)
    · exact Or.inr (mem_iUnion.2 ⟨⟨k, e⟩, hk⟩)
  · refine eq_empty_iff_forall_notMem.2 fun z ⟨hz, hzi, hzj⟩ => ?_
    obtain ⟨⟨j, hj⟩, hzj⟩ := mem_iUnion.1 hzj
    exact hd i j (Ne.symm hj) z hz hzi hzj
  · obtain ⟨⟨j, hj⟩, hxj⟩ := mem_iUnion.1 (h hx)
    exact hd i j (Ne.symm hj) x hx hi hxj

/-- A curve whose image lies in another curve of the same system is that curve. -/
theorem CurveSystem.eq_of_image_subset (C : CurveSystem) {s s' : Fin C.m ⊕ Fin C.l}
    (h : C.curve s '' Icc 0 1 ⊆ C.curve s' '' Icc 0 1) : s = s' := by
  by_contra hne
  have hz : C.curve s 0 ∈ C.curve s '' Icc 0 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  exact Set.disjoint_left.1 (C.disjoint hne) hz (h hz)

/-- A closed string of a planar diagram misses its internal discs. -/
theorem PlanarDiagram.loop_disjoint_disc (P : PlanarDiagram) (c : Fin P.curves.l)
    (i : Fin P.n) : Disjoint (P.curves.curve (.inr c) '' Icc 0 1) (P.disc i.succ) := by
  refine Set.disjoint_left.2 fun z hz hzi => ?_
  have hzs : z ∈ P.curves.support := mem_iUnion.2 ⟨_, hz⟩
  have hze : z ∉ range P.curves.endpoint := by
    rintro ⟨⟨a, b⟩, rfl⟩
    refine Set.disjoint_left.1 (P.curves.disjoint (show Sum.inl a ≠ Sum.inr c from
      Sum.inl_ne_inr)) ⟨bif b then 1 else 0, ?_, rfl⟩ hz
    cases b <;> simp
  exact (P.interior ⟨hzs, hze⟩).2 (mem_iUnion.2 ⟨i, hzi⟩)

omit [∀ c, AddCommGroup (V c)] [∀ c, Module K (V c)] in
/-- With no distinguished loops, the closed strings of `T` missing `D` are exactly the closed
strings of the honest tangle: a new `2`-disc swallows no closed string of `T`.
Catalogue: qt-con-honest-tangle-associated-to-a-distinguished-curve-tangle-and. -/
theorem PlanarTangle.IsHonest.curves_l_eq {T S : PlanarTangle} {D : T.DistinguishedCurves}
    {w : ℂ} {x : ∀ i : Fin T.diagram.n, V (T.discColour i.succ)} {u u' : V (.pos 1)}
    {y : ∀ i : Fin S.diagram.n, V (S.discColour i.succ)} (h : T.IsHonest D w x u u' S y)
    (hl : D.curves.l = 0) (hc : ∀ c, Disjoint (T.strings (.inr c)) D.curves.support) :
    S.diagram.curves.l = T.diagram.curves.l := by
  classical
  dsimp only [IsHonest] at h
  obtain ⟨hn, -, -, -, -, -, hsupp, -, -, hnew⟩ := h
  set X := D.curves.support ∩ T.diagram.curves.support with hX
  set B := ⋃ (i : Fin S.diagram.n) (_ : T.diagram.n ≤ (i : ℕ)), S.diagram.disc i.succ with hB
  have hXB : X ⊆ B := by
    have hex : ∀ i : Fin S.diagram.n, T.diagram.n ≤ (i : ℕ) → ∃ p, p ∈ X ∩ S.diagram.disc i.succ :=
      fun i hi => Set.nonempty_of_ncard_ne_zero (by rw [(hnew i hi).2.1]; exact one_ne_zero)
    choose! p hp using hex
    let idx : Fin X.ncard → Fin S.diagram.n := fun k =>
      (⟨T.diagram.n + k, by have := k.2; omega⟩ : Fin S.diagram.n)
    have hidx : ∀ k, T.diagram.n ≤ (idx k : ℕ) := fun k => Nat.le_add_right _ _
    have hle : X.ncard ≤ (X ∩ B).ncard := by
      have := Set.ncard_le_ncard_of_injOn (s := (univ : Set (Fin X.ncard))) (t := X ∩ B)
        (fun k => p (idx k))
        (fun k _ => ⟨(hp _ (hidx k)).1, mem_iUnion₂.2 ⟨idx k, hidx k, (hp _ (hidx k)).2⟩⟩)
        (fun k _ k' _ e => by
          by_contra hne
          have hne' : idx k ≠ idx k' := fun e' => hne (Fin.ext (by
            have := congrArg Fin.val e'; simp only [idx] at this; omega))
          have h' := (hp _ (hidx k')).2
          rw [← show p (idx k) = p (idx k') from e] at h'
          exact Set.disjoint_left.1 (S.diagram.disjoint hne') (hp _ (hidx k)).2 h')
        ((D.finite).subset inter_subset_left)
      simpa [Set.ncard_univ] using this
    have := Set.eq_of_subset_of_ncard_le inter_subset_left hle D.finite
    exact fun z hz => by rw [← this] at hz; exact hz.2
  have hclosed : ∀ (C : CurveSystem) s, IsClosed (C.curve s '' Icc 0 1) := fun C s =>
    (isCompact_Icc.image (C.smooth s).continuous).isClosed
  have hconn : ∀ (C : CurveSystem) s, IsPreconnected (C.curve s '' Icc 0 1) := fun C s =>
    isPreconnected_Icc.image _ (C.smooth s).continuous.continuousOn
  have hnonempty : ∀ (C : CurveSystem) s, (C.curve s '' Icc 0 1).Nonempty := fun C s =>
    ⟨_, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hloop : ∀ (C C' : CurveSystem) c a,
      ¬C.curve (.inr c) '' Icc 0 1 ⊆ C'.curve (.inl a) '' Icc 0 1 := fun C C' c a =>
    loop_image_not_subset_arc (C.smooth _).continuous (C.periodic c) (C.injOn_loop c)
      (C'.smooth _).continuous (C'.injOn_arc a)
  have hg : ∀ c : Fin T.diagram.curves.l, ∃ c' : Fin S.diagram.curves.l,
      T.strings (.inr c) ⊆ S.strings (.inr c') := by
    intro c
    have hcov : T.strings (.inr c) ⊆ ⋃ s, S.strings s := by
      intro z hz
      have hzB : z ∉ B := by
        intro hzB
        obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 hzB
        obtain ⟨q, ⟨hq, hqX⟩, -⟩ := (hnew i hi).2.2.1 (.inr c) ⟨z, hz, hzi⟩
        exact Set.disjoint_left.1 (hc c) hq hqX.1
      have : z ∈ S.diagram.curves.support ∪ B := by
        rw [hsupp]; exact Or.inl (Or.inl (mem_iUnion.2 ⟨_, hz⟩))
      exact this.resolve_right hzB
    obtain ⟨s, hs⟩ := exists_subset_of_isPreconnected S.strings (hconn _ _) (hnonempty _ _)
      (fun s => hclosed _ s) hcov (fun i j hij z _ hzi hzj =>
        Set.disjoint_left.1 (S.diagram.curves.disjoint hij) hzi hzj)
    rcases s with a | c'
    · exact absurd hs (hloop _ _ c a)
    · exact ⟨c', hs⟩
  have hf : ∀ c' : Fin S.diagram.curves.l, ∃ c : Fin T.diagram.curves.l,
      S.strings (.inr c') ⊆ T.strings (.inr c) := by
    intro c'
    have hB' : ∀ z ∈ S.strings (.inr c'), z ∉ B := fun z hz hzB => by
      obtain ⟨i, -, hzi⟩ := mem_iUnion₂.1 hzB
      exact Set.disjoint_left.1 (S.diagram.loop_disjoint_disc c' i) hz hzi
    let F : (Fin T.diagram.curves.m ⊕ Fin T.diagram.curves.l) ⊕ Fin D.curves.m → Set ℂ :=
      Sum.elim T.strings fun a => D.curves.curve (.inl a) '' Icc 0 1
    have hcov : S.strings (.inr c') ⊆ ⋃ i, F i := by
      intro z hz
      have : z ∈ T.diagram.curves.support ∪ D.curves.support ∪ B := by
        rw [← hsupp]; exact Or.inl (mem_iUnion.2 ⟨_, hz⟩)
      rcases this with (hzT | hzD) | hzB
      · obtain ⟨s, hs⟩ := mem_iUnion.1 hzT
        exact mem_iUnion.2 ⟨.inl s, hs⟩
      · obtain ⟨d, hd⟩ := mem_iUnion.1 hzD
        rcases d with a | e
        · exact mem_iUnion.2 ⟨.inr a, hd⟩
        · exact absurd e.2 (by omega)
      · exact absurd hzB (hB' z hz)
    obtain ⟨i, hi⟩ := exists_subset_of_isPreconnected F (hconn _ _) (hnonempty _ _)
      (fun i => by rcases i with s | a <;> exact hclosed _ _) hcov (by
        rintro (s | a) (s' | a') hne z hz hzi hzj
        · exact Set.disjoint_left.1 (T.diagram.curves.disjoint fun e => hne (congrArg _ e)) hzi hzj
        · exact hB' z hz (hXB ⟨mem_iUnion.2 ⟨.inl a', hzj⟩, mem_iUnion.2 ⟨s, hzi⟩⟩)
        · exact hB' z hz (hXB ⟨mem_iUnion.2 ⟨.inl a, hzi⟩, mem_iUnion.2 ⟨s', hzj⟩⟩)
        · exact Set.disjoint_left.1 (D.curves.disjoint fun e =>
            hne (congrArg Sum.inr (Sum.inl_injective e))) hzi hzj)
    rcases i with (a | c) | a
    · exact absurd hi (hloop _ _ c' a)
    · exact ⟨c, hi⟩
    · exact absurd hi (hloop _ _ c' a)
  choose f hf using hf
  choose g hg using hg
  have hfi : Function.Injective f := fun c₁ c₂ e => by
    have h₁ := S.diagram.curves.eq_of_image_subset ((hf c₁).trans (hg (f c₁)))
    have h₂ := S.diagram.curves.eq_of_image_subset ((hf c₂).trans (hg (f c₂)))
    rw [e] at h₁
    exact Sum.inr_injective (h₁.trans h₂.symm)
  have hgi : Function.Injective g := fun c₁ c₂ e => by
    have h₁ := T.diagram.curves.eq_of_image_subset ((hg c₁).trans (hf (g c₁)))
    have h₂ := T.diagram.curves.eq_of_image_subset ((hg c₂).trans (hf (g c₂)))
    rw [e] at h₁
    exact Sum.inr_injective (h₁.trans h₂.symm)
  simpa using le_antisymm (Fintype.card_le_of_injective f hfi)
    (Fintype.card_le_of_injective g hgi)

/-- `(1, 2, 3)` lies in the even orbit (the identity completes it).
Catalogue: qt-con-the-a4-even-orbit-3-box-and-its-map-to-the-homfly-planar-alg. -/
theorem mem_evenTriples_id : (![0, 1, 2] : Fin 3 → Fin 4) ∈ evenTriples :=
  ⟨⟨1, one_mem _⟩, by ext i; fin_cases i <;> rfl⟩

/-- `(2, 1, 3)` is not in the even orbit: its completion is the transposition `(1 2)`.
Catalogue: qt-con-the-a4-even-orbit-3-box-and-its-map-to-the-homfly-planar-alg. -/
theorem not_mem_evenTriples_swap : (![1, 0, 2] : Fin 3 → Fin 4) ∉ evenTriples := by
  rintro ⟨⟨σ, hσ⟩, h⟩
  have h0 : σ 0 = 1 := congrFun h 0
  have h1 : σ 1 = 0 := congrFun h 1
  have h2 : σ 2 = 2 := congrFun h 2
  have h3 : σ 3 = 3 := by
    have n0 : σ 3 ≠ σ 0 := σ.injective.ne (by decide)
    have n1 : σ 3 ≠ σ 1 := σ.injective.ne (by decide)
    have n2 : σ 3 ≠ σ 2 := σ.injective.ne (by decide)
    rw [h0] at n0; rw [h1] at n1; rw [h2] at n2
    revert n0 n1 n2; generalize σ 3 = a; revert a; decide
  have hs : σ = Equiv.swap 0 1 := by
    ext i; fin_cases i <;> simp [h0, h1, h2, h3, Equiv.swap_apply_of_ne_of_ne]
  rw [Equiv.Perm.mem_alternatingGroup, hs, Equiv.Perm.sign_swap (by decide)] at hσ
  exact absurd hσ (by decide)

/-- The generator `e - ½ · t` of `P(H)` takes the value `-1` at the constant triple `(1, 1, 1)`,
which lies outside the even orbit and has its three spins all the same.
Catalogue: qt-con-the-a4-even-orbit-3-box-and-its-map-to-the-homfly-planar-alg. -/
theorem a4EvenOrbitLabel_const :
    a4EvenOrbitLabel ℚ 3 ⟨rfl⟩ ![0, 0, 0] = -1 := by
  have : (![0, 0, 0] : Fin 3 → Fin 4) ∉ evenTriples := by
    rintro ⟨σ, h⟩
    have := (σ : Equiv.Perm (Fin 4)).injective ((congrFun h 0).trans (congrFun h 1).symm)
    exact absurd this (by decide)
  simp [a4EvenOrbitLabel, a4EvenOrbitBox, this]

/-- The generator `e - ½ · t` vanishes at every triple `(a, b, a)` with `b ≠ a`: it is outside the
even orbit and its three spins are not all the same.
Catalogue: qt-con-the-a4-even-orbit-3-box-and-its-map-to-the-homfly-planar-alg. -/
theorem a4EvenOrbitLabel_aba :
    ∀ a b : Fin 4, a ≠ b → a4EvenOrbitLabel ℚ 3 ⟨rfl⟩ ![a, b, a] = 0 := by
  intro a b hab
  have : (![a, b, a] : Fin 3 → Fin 4) ∉ evenTriples := by
    rintro ⟨σ, h⟩
    have := (σ : Equiv.Perm (Fin 4)).injective ((congrFun h 0).trans (congrFun h 2).symm)
    exact absurd this (by decide)
  simp [a4EvenOrbitLabel, a4EvenOrbitBox, this, hab, hab.symm]

/-- The generator `e - ½ · t` vanishes at `(1, 1, 2)` and at `(2, 1, 1)`: two spins agreeing is
not enough, the three must all be the same.
Catalogue: qt-con-the-a4-even-orbit-3-box-and-its-map-to-the-homfly-planar-alg. -/
theorem a4EvenOrbitLabel_aab_baa :
    a4EvenOrbitLabel ℚ 3 ⟨rfl⟩ ![0, 0, 1] = 0 ∧ a4EvenOrbitLabel ℚ 3 ⟨rfl⟩ ![1, 0, 0] = 0 := by
  have h₁ : (![0, 0, 1] : Fin 3 → Fin 4) ∉ evenTriples := by
    rintro ⟨σ, h⟩
    have := (σ : Equiv.Perm (Fin 4)).injective ((congrFun h 0).trans (congrFun h 1).symm)
    exact absurd this (by decide)
  have h₂ : (![1, 0, 0] : Fin 3 → Fin 4) ∉ evenTriples := by
    rintro ⟨σ, h⟩
    have := (σ : Equiv.Perm (Fin 4)).injective ((congrFun h 1).trans (congrFun h 2).symm)
    exact absurd this (by decide)
  constructor
  · simp [a4EvenOrbitLabel, a4EvenOrbitBox, h₁]
  · simp [a4EvenOrbitLabel, a4EvenOrbitBox, h₂]

end PlanarAlgebra

namespace PlanarAlgebra.DiamCross

open Filter Topology
open scoped ContDiff

theorem mem_ball_iff_sq (z c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    z ∈ ball c r ↔ (z.re - c.re) ^ 2 + (z.im - c.im) ^ 2 < r ^ 2 := by
  have hd : dist z c ^ 2 = (z.re - c.re) ^ 2 + (z.im - c.im) ^ 2 := by
    rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]; ring
  rw [mem_ball, ← hd, sq_lt_sq₀ dist_nonneg hr]

theorem mem_sphere_iff_sq (z c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    z ∈ sphere c r ↔ (z.re - c.re) ^ 2 + (z.im - c.im) ^ 2 = r ^ 2 := by
  have hd : dist z c ^ 2 = (z.re - c.re) ^ 2 + (z.im - c.im) ^ 2 := by
    rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]; ring
  rw [mem_sphere, ← hd]
  exact ⟨fun h => by rw [h], fun h => by nlinarith [dist_nonneg (x := z) (y := c)]⟩

/-- A point approached along `a + e v`, `e ↓ 0`, from inside `S` lies in the closure of `S`. -/
theorem mem_closure_of_ray {S : Set ℂ} (a v : ℂ) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ e ∈ Ioo 0 δ, a + (e : ℂ) * v ∈ S) : a ∈ closure S := by
  have ht : Tendsto (fun e : ℝ => a + (e : ℂ) * v) (𝓝[>] 0) (𝓝 a) := by
    have : Continuous fun e : ℝ => a + (e : ℂ) * v := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto ht (mem_of_superset (Ioo_mem_nhdsGT hδ) h)

/-- A connected component of `F ⊆ {g ≠ 0}` through a point with `g > 0` is `F ∩ {g > 0}` when
that set is preconnected. -/
theorem connectedComponentIn_eq_pos {F : Set ℂ} {g : ℂ → ℝ} (hg : Continuous g)
    (hF : ∀ z ∈ F, g z ≠ 0) (hP : IsPreconnected (F ∩ {z | 0 < g z})) {x : ℂ} (hx : x ∈ F)
    (hgx : 0 < g x) : connectedComponentIn F x = F ∩ {z | 0 < g z} := by
  refine Subset.antisymm (fun y hy => ?_) (hP.subset_connectedComponentIn ⟨hx, hgx⟩
    inter_subset_left)
  have hyF := connectedComponentIn_subset F x hy
  refine ⟨hyF, show 0 < g y from lt_of_not_ge fun hle => ?_⟩
  have hlt : g y < 0 := lt_of_le_of_ne hle (hF y hyF)
  obtain ⟨w, hw, hw0⟩ := isPreconnected_connectedComponentIn.intermediate_value hy
    (mem_connectedComponentIn hx) hg.continuousOn ⟨hlt.le, hgx.le⟩
  exact hF w (connectedComponentIn_subset F x hw) hw0

/-- The vertical segment `t ↦ (0, α + βt)`. -/
def vseg (α β : ℝ) (t : ℝ) : ℂ := ⟨0, α + β * t⟩

theorem hasDerivAt_vseg (α β t : ℝ) : HasDerivAt (vseg α β) (β * Complex.I) t := by
  have e : vseg α β = fun t => ((α + β * t : ℝ) : ℂ) * Complex.I := by
    funext t; apply Complex.ext <;> simp [vseg]
  rw [e]
  simpa using (((hasDerivAt_id t).const_mul β).const_add α).ofReal_comp.mul_const Complex.I

theorem contDiff_vseg (α β : ℝ) : ContDiff ℝ ∞ (vseg α β) := by
  have e : vseg α β = fun t => ((α + β * t : ℝ) : ℂ) * Complex.I := by
    funext t; apply Complex.ext <;> simp [vseg]
  rw [e]
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).mul
    contDiff_const

theorem mem_vseg_image (α β t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) {y : ℝ} (hy : α + β * t = y) :
    (⟨0, y⟩ : ℂ) ∈ vseg α β '' Icc 0 1 := ⟨t, ht, by rw [← hy]; rfl⟩

theorem transversal_refl {y β : ℝ} (hy : y ≠ 0) (hβ : β ≠ 0) :
    (starRingEnd ℂ ((Homeomorph.refl ℂ).symm ⟨0, y⟩) *
      fderiv ℝ (Homeomorph.refl ℂ).symm ⟨0, y⟩ (β * Complex.I)).re ≠ 0 := by
  have h : fderiv ℝ (⇑(Homeomorph.refl ℂ).symm) ⟨0, y⟩ = ContinuousLinearMap.id ℝ ℂ := fderiv_id
  rw [h]
  simpa using mul_ne_zero hy hβ

/-- The left semicircle is the component of `-1` in the circle minus `±i`. -/
theorem cc_leftArc :
    connectedComponentIn (sphere (0 : ℂ) 1 \ ↑({⟨0, -1⟩, ⟨0, 1⟩} : Finset ℂ)) (-1) =
      sphere 0 1 ∩ {z | z.re < 0} := by
  have hpre : IsPreconnected (sphere (0 : ℂ) 1 ∩ {z | z.re < 0}) := by
    have h : sphere (0 : ℂ) 1 ∩ {z | z.re < 0} =
        (fun y : ℝ => (⟨-Real.sqrt (1 - y ^ 2), y⟩ : ℂ)) '' Ioo (-1) 1 := by
      ext z
      rw [mem_inter_iff, mem_sphere_iff_sq _ _ zero_le_one]
      simp only [Complex.zero_re, Complex.zero_im, sub_zero, one_pow, Set.mem_ofPred_eq,
        mem_image, mem_Ioo]
      constructor
      · rintro ⟨h1, h2⟩
        have hr : 0 < z.re ^ 2 := by nlinarith
        have him := abs_lt.1 ((sq_lt_one_iff_abs_lt_one z.im).1 (by linarith))
        refine ⟨z.im, him, Complex.ext ?_ rfl⟩
        show -Real.sqrt (1 - z.im ^ 2) = z.re
        rw [show 1 - z.im ^ 2 = (-z.re) ^ 2 by linarith, Real.sqrt_sq (by linarith)]; ring
      · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
        have hs : 0 < 1 - y ^ 2 := by nlinarith
        refine ⟨?_, ?_⟩
        · show (-Real.sqrt (1 - y ^ 2)) ^ 2 + y ^ 2 = 1
          rw [neg_sq, Real.sq_sqrt hs.le]; ring
        · show -Real.sqrt (1 - y ^ 2) < 0
          exact neg_neg_of_pos (Real.sqrt_pos.2 hs)
    have hc : Continuous fun y : ℝ => (⟨-Real.sqrt (1 - y ^ 2), y⟩ : ℂ) := by
      have e : (fun y : ℝ => (⟨-Real.sqrt (1 - y ^ 2), y⟩ : ℂ)) =
          fun y : ℝ => ((-Real.sqrt (1 - y ^ 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I := by
        funext y; apply Complex.ext <;> simp
      rw [e]; fun_prop
    rw [h]
    exact isPreconnected_Ioo.image _ hc.continuousOn
  have e : sphere (0 : ℂ) 1 \ ↑({⟨0, -1⟩, ⟨0, 1⟩} : Finset ℂ) = sphere 0 1 ∩ {z | z.re ≠ 0} := by
    ext z
    rw [Set.mem_sdiff, mem_inter_iff, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff]
    show _ ∧ _ ↔ _ ∧ z.re ≠ 0
    refine and_congr_right fun hz => ?_
    rw [mem_sphere_iff_sq _ _ zero_le_one] at hz
    simp only [Complex.zero_re, Complex.zero_im, sub_zero, one_pow] at hz
    constructor
    · intro h h0
      have h1 : (z.im - 1) * (z.im + 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 h1 with h1 | h1
      · exact h (Or.inr (Complex.ext h0 (by linarith : z.im = 1)))
      · exact h (Or.inl (Complex.ext h0 (by linarith : z.im = -1)))
    · intro h
      rintro (rfl | rfl) <;> simp at h
  have hm : (-1 : ℂ) ∈ sphere (0 : ℂ) 1 ∩ {z | z.re ≠ 0} := ⟨by simp, by simp⟩
  have eL : sphere (0 : ℂ) 1 ∩ {z | z.re < 0} =
      (sphere 0 1 ∩ {z | z.re ≠ 0}) ∩ {z | 0 < -z.re} := by
    ext z
    simp only [mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.ne⟩, by linarith⟩
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, by linarith⟩
  rw [e, connectedComponentIn_eq_pos Complex.continuous_re.neg (fun z hz => neg_ne_zero.2 hz.2)
    (eL ▸ hpre) hm (by simp)]
  exact eL.symm

/-- The horizontal segment `t ↦ -1 + 2t` from `-1` to `1`. -/
def hseg (t : ℝ) : ℂ := ((-1 + 2 * t : ℝ) : ℂ)

theorem hasDerivAt_hseg (t : ℝ) : HasDerivAt hseg (2 : ℂ) t := by
  have h : HasDerivAt (fun t : ℝ => -1 + 2 * t) (2 : ℝ) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).const_add (-1)
  unfold hseg
  convert h.ofReal_comp using 1
  norm_num

theorem contDiff_hseg : ContDiff ℝ ∞ hseg :=
  Complex.ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id))

theorem isOrientedDiffeo_refl : IsOrientedDiffeo (Homeomorph.refl ℂ) := by
  refine ⟨contDiff_id, contDiff_id, fun z => ?_⟩
  have h : fderiv ℝ (⇑(Homeomorph.refl ℂ)) z = ContinuousLinearMap.id ℝ ℂ := fderiv_id
  rw [h, ContinuousLinearMap.coe_id, LinearMap.det_id]
  exact zero_lt_one

/-- The tangle on a diagram whose regions lie off the imaginary axis, with preconnected left and
right halves: black on the right, starred intervals `σ i` in the closure of the left half. -/
def twoSided (D : PlanarDiagram) (hre : ∀ z ∈ D.complement, z.re ≠ 0)
    (hL : IsPreconnected (D.complement ∩ {z | z.re < 0}))
    (hR : IsPreconnected (D.complement ∩ {z | 0 < z.re}))
    (x₀ : ℂ) (hx₀ : x₀ ∈ D.complement) (hx₀' : x₀.re < 0)
    (σ : Fin (D.n + 1) → Set ℂ)
    (hσ : ∀ i, D.colour i ≠ 0 →
      (∃ z ∈ D.chart i '' sphere 0 1 \ ↑(D.marks i),
        σ i = connectedComponentIn (D.chart i '' sphere 0 1 \ ↑(D.marks i)) z) ∧
      σ i ⊆ closure (D.complement ∩ {z | z.re < 0})) :
    PlanarTangle :=
  have eL : {z : ℂ | z.re < 0} = {z | 0 < -z.re} := by ext; simp
  have hcL : ∀ x ∈ D.complement, x.re < 0 →
      connectedComponentIn D.complement x = D.complement ∩ {z | z.re < 0} := fun x hx h => by
    rw [eL] at hL ⊢
    exact connectedComponentIn_eq_pos Complex.continuous_re.neg
      (fun z hz => neg_ne_zero.2 (hre z hz))
      hL hx (neg_pos.2 h)
  have hcR : ∀ x ∈ D.complement, 0 < x.re →
      connectedComponentIn D.complement x = D.complement ∩ {z | 0 < z.re} := fun x hx h =>
    connectedComponentIn_eq_pos Complex.continuous_re hre hR hx h
  { diagram := D
    black := D.complement ∩ {z | 0 < z.re}
    black_sub := inter_subset_left
    black_union := fun x hx => (hcR x hx.1 hx.2).le
    alternate := by
      intro x hx y hy hne _
      rcases (hre x hx).lt_or_gt with hxl | hxr <;> rcases (hre y hy).lt_or_gt with hyl | hyr
      · exact absurd ((hcL x hx hxl).trans (hcL y hy hyl).symm) hne
      · exact ⟨fun h => absurd h.2 (not_lt.2 hxl.le), fun h => absurd ⟨hy, hyr⟩ h⟩
      · exact ⟨fun _ h => absurd h.2 (not_lt.2 hyl.le), fun _ => ⟨hx, hxr⟩⟩
      · exact absurd ((hcR x hx hxr).trans (hcR y hy hyr).symm) hne
    star := fun i => if D.colour i = 0 then ∅ else σ i
    star_zero := fun i h => if_pos h
    star_spec := fun i h => by
      rw [if_neg h]
      exact ⟨(hσ i h).1, x₀, ⟨hx₀, fun hb => lt_asymm hx₀' hb.2⟩, by
        rw [hcL x₀ hx₀ hx₀']; exact (hσ i h).2⟩ }

/-- `m` vertical arcs and no closed curves. -/
def vCurves {m : ℕ} (α β : Fin m → ℝ) (hβ : ∀ a, β a ≠ 0)
    (hdisj : Pairwise fun a b =>
      Disjoint (vseg (α a) (β a) '' Icc 0 1) (vseg (α b) (β b) '' Icc 0 1)) : CurveSystem where
  m := m
  l := 0
  curve := Sum.elim (fun a => vseg (α a) (β a)) fun c => c.elim0
  smooth := by rintro (a | c); exacts [contDiff_vseg _ _, c.elim0]
  regular := by
    rintro (a | c) t
    · rw [Sum.elim_inl, (hasDerivAt_vseg _ _ t).deriv]
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 (hβ a)) Complex.I_ne_zero
    · exact c.elim0
  injOn_arc := fun a t _ t' _ h => mul_left_cancel₀ (hβ a)
    (by have h' : α a + β a * t = α a + β a * t' := congrArg Complex.im h; linarith)
  periodic := fun c => c.elim0
  injOn_loop := fun c => c.elim0
  disjoint := by
    rintro (a | c) (b | d) h
    · exact hdisj fun e => h (congrArg Sum.inl e)
    · exact d.elim0
    · exact c.elim0
    · exact c.elim0

theorem vCurves_support_re {m : ℕ} {α β : Fin m → ℝ} {hβ hdisj} {z : ℂ}
    (hz : z ∈ (vCurves α β hβ hdisj).support) : z.re = 0 := by
  obtain ⟨s, hs⟩ := mem_iUnion.1 hz
  rcases s with a | c
  · obtain ⟨t, -, rfl⟩ := hs; rfl
  · exact c.elim0

/-- The vertical diameter from `-i` to `i`. -/
abbrev diamCurves : CurveSystem :=
  vCurves (fun _ : Fin 1 => -1) (fun _ => 2) (fun _ => two_ne_zero)
    fun a b h => absurd (Subsingleton.elim a b) h

/-- The disc-free `1`-tangle diagram: marks `±i`, joined by the vertical diameter. -/
def diamDiagram : PlanarDiagram where
  n := 0
  chart := fun _ => Homeomorph.refl ℂ
  chart_diffeo := fun _ => isOrientedDiffeo_refl
  chart_zero := rfl
  inside := fun i => i.elim0
  disjoint := fun i => i.elim0
  colour := fun _ => 1
  marks := fun _ => {⟨0, -1⟩, ⟨0, 1⟩}
  card_marks := fun _ => by
    rw [Finset.card_pair (by simp [Complex.ext_iff]; norm_num)]
  marks_sub := fun _ z hz => by
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at hz
    refine ⟨z, ?_, rfl⟩
    rw [mem_sphere_iff_sq _ _ zero_le_one]
    rcases hz with rfl | rfl <;> norm_num
  curves := diamCurves
  interior := by
    rintro z ⟨hz, hne⟩
    obtain ⟨s, hs⟩ := mem_iUnion.1 hz
    rcases s with a | c
    · obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hs
      refine ⟨?_, by simp⟩
      rw [mem_ball_iff_sq _ _ zero_le_one]
      rcases ht0.eq_or_lt with rfl | ht0
      · exact absurd ⟨(a, false), rfl⟩ hne
      rcases ht1.eq_or_lt with rfl | ht1
      · exact absurd ⟨(a, true), rfl⟩ hne
      show (0 - 0) ^ 2 + (-1 + 2 * t - 0) ^ 2 < 1 ^ 2
      nlinarith
    · exact c.elim0
  transversal := by
    rintro ⟨a, b⟩ i -
    have hd : deriv (diamCurves.curve (.inl a)) (bif b then 1 else 0) = (2 : ℝ) * Complex.I :=
      (hasDerivAt_vseg _ _ _).deriv
    have he : diamCurves.endpoint (a, b) = ⟨0, -1 + 2 * bif b then 1 else 0⟩ := rfl
    dsimp only
    rw [hd, he]
    exact transversal_refl (by cases b <;> norm_num) two_ne_zero
  ends := by
    have e : ∀ a b, diamCurves.endpoint (a, b) = ⟨0, -1 + 2 * bif b then 1 else 0⟩ :=
      fun _ _ => rfl
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨a, b⟩ -
      refine ⟨0, ?_⟩
      show diamCurves.endpoint (a, b) ∈ _
      rw [e]
      cases b <;> norm_num
    · rintro ⟨a, b⟩ - ⟨a', b'⟩ - h
      have h' := congrArg Complex.im h
      rw [e, e] at h'
      have ha : a = a' := Fin.ext (by
        have := a.isLt; have := a'.isLt; change _ < 1 at *; omega)
      subst ha
      cases b <;> cases b'
      · rfl
      · norm_num at h'
      · norm_num at h'
      · rfl
    · rintro p ⟨i, hp⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact ⟨(⟨0, one_pos⟩, false), trivial, by rw [e]; norm_num⟩
      · exact ⟨(⟨0, one_pos⟩, true), trivial, by rw [e]; norm_num⟩

theorem diamDiagram_complement :
    diamDiagram.complement = ball 0 1 ∩ {z | z.re ≠ 0} := by
  ext z
  simp only [PlanarDiagram.complement, Set.mem_sdiff, mem_union, mem_iUnion, mem_inter_iff]
  constructor
  · rintro ⟨hb, hn⟩
    refine ⟨hb, fun h0 => hn (Or.inl ?_)⟩
    have hb' := (mem_ball_iff_sq _ _ zero_le_one).1 hb
    simp only [Complex.zero_re, Complex.zero_im, sub_zero, h0] at hb'
    have hz : z = ⟨0, z.im⟩ := Complex.ext h0 rfl
    rw [hz]
    exact mem_iUnion.2 ⟨.inl ⟨0, one_pos⟩, mem_vseg_image (-1) 2 ((z.im + 1) / 2)
      ⟨by nlinarith, by nlinarith⟩ (by ring)⟩
  · rintro ⟨hb, h0⟩
    refine ⟨hb, ?_⟩
    rintro (h | ⟨i, -⟩)
    · exact h0 (vCurves_support_re (hβ := fun _ => two_ne_zero)
        (hdisj := fun a b h => absurd (Subsingleton.elim a b) h) h)
    · exact i.elim0

/-- The starred interval of the diameter tangle: the left semicircle is a component of the circle
minus `±i`. -/
theorem diam_star_cc : ∃ z ∈ diamDiagram.chart 0 '' sphere 0 1 \ ↑(diamDiagram.marks 0),
    sphere 0 1 ∩ {z | z.re < 0} =
      connectedComponentIn (diamDiagram.chart 0 '' sphere 0 1 \ ↑(diamDiagram.marks 0)) z := by
  have hm : (-1 : ℂ) ∈ sphere (0 : ℂ) 1 \ ↑({⟨0, -1⟩, ⟨0, 1⟩} : Finset ℂ) :=
    ⟨by simp, by simp [Complex.ext_iff]⟩
  refine ⟨-1, ⟨⟨-1, hm.1, rfl⟩, hm.2⟩, ?_⟩
  show _ = connectedComponentIn (Homeomorph.refl ℂ '' sphere 0 1 \
    ↑({⟨0, -1⟩, ⟨0, 1⟩} : Finset ℂ)) (-1)
  rw [show ⇑(Homeomorph.refl ℂ) = id from rfl, image_id, cc_leftArc]

theorem diam_star_closure : sphere 0 1 ∩ {z | z.re < 0} ⊆
    closure (diamDiagram.complement ∩ {z | z.re < 0}) := by
  rintro z ⟨hz, hr⟩
  rw [mem_sphere_iff_sq _ _ zero_le_one] at hz
  simp only [Complex.zero_re, Complex.zero_im, sub_zero, one_pow] at hz
  refine mem_closure_of_ray z (-z) one_pos fun e ⟨he0, he1⟩ => ?_
  have h : z + (e : ℂ) * -z = ((1 - e : ℝ) : ℂ) * z := by push_cast; ring
  have hre : (((1 - e : ℝ) : ℂ) * z).re = (1 - e) * z.re := Complex.re_ofReal_mul _ _
  have him : (((1 - e : ℝ) : ℂ) * z).im = (1 - e) * z.im := Complex.im_ofReal_mul _ _
  have hneg : (1 - e) * z.re < 0 := mul_neg_of_pos_of_neg (by linarith) hr
  rw [h, diamDiagram_complement]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [mem_ball_iff_sq _ _ zero_le_one]
    simp only [Complex.zero_re, Complex.zero_im, sub_zero, hre, him]
    have key : ((1 - e) * z.re) ^ 2 + ((1 - e) * z.im) ^ 2 = (1 - e) ^ 2 := by
      rw [mul_pow, mul_pow, ← mul_add, hz, mul_one]
    nlinarith [key, mul_pos he0 (sub_pos.2 he1)]
  · show (((1 - e : ℝ) : ℂ) * z).re ≠ 0
    rw [hre]; exact hneg.ne
  · show (((1 - e : ℝ) : ℂ) * z).re < 0
    rw [hre]; exact hneg

/-- The disc-free `1`-tangle: the vertical diameter, black on the right. -/
def diamTangle : PlanarTangle :=
  twoSided diamDiagram
    (fun z hz => by rw [diamDiagram_complement] at hz; exact hz.2)
    (by
      rw [diamDiagram_complement, inter_assoc,
        show {z : ℂ | z.re ≠ 0} ∩ {z | z.re < 0} = {z | z.re < 0} by ext; simp; intro h; linarith]
      exact ((convex_ball 0 1).inter (convex_halfSpace_re_lt 0)).isPreconnected)
    (by
      rw [diamDiagram_complement, inter_assoc,
        show {z : ℂ | z.re ≠ 0} ∩ {z | 0 < z.re} = {z | 0 < z.re} by ext; simp; intro h; linarith]
      exact ((convex_ball 0 1).inter (convex_halfSpace_re_gt 0)).isPreconnected)
    (-1 / 2) (by rw [diamDiagram_complement]; norm_num) (by norm_num)
    (fun _ => sphere 0 1 ∩ {z | z.re < 0}) (fun _ _ => ⟨diam_star_cc, diam_star_closure⟩)

theorem diamTangle_n : diamTangle.diagram.n = 0 := rfl

theorem diamTangle_l : diamTangle.diagram.curves.l = 0 := rfl

theorem diamTangle_curves : diamTangle.diagram.curves = diamCurves := rfl

theorem deriv_of_eq_diamCurves (C : CurveSystem) (hC : C = diamCurves) (a : Fin C.m) (t : ℝ) :
    deriv (C.curve (.inl a)) t = (2 : ℝ) * Complex.I := by
  subst hC
  exact (hasDerivAt_vseg (-1) 2 t).deriv

/-- The horizontal diameter from `-1` to `1`, as a one-arc curve system. -/
def hCurves : CurveSystem where
  m := 1
  l := 0
  curve := Sum.elim (fun _ => hseg) fun c => c.elim0
  smooth := by rintro (a | c); exacts [contDiff_hseg, c.elim0]
  regular := by
    rintro (a | c) t
    · rw [Sum.elim_inl, (hasDerivAt_hseg t).deriv]; exact two_ne_zero
    · exact c.elim0
  injOn_arc := fun _ t _ t' _ h => by
    have h' : -1 + 2 * t = -1 + 2 * t' := Complex.ofReal_injective h
    linarith
  periodic := fun c => c.elim0
  injOn_loop := fun c => c.elim0
  disjoint := by
    rintro (a | c) (b | d) h
    · exact absurd (congrArg Sum.inl (Subsingleton.elim a b)) h
    · exact d.elim0
    · exact c.elim0
    · exact c.elim0

theorem hCurves_support_im {z : ℂ} (hz : z ∈ hCurves.support) : z.im = 0 := by
  obtain ⟨s, hs⟩ := mem_iUnion.1 hz
  rcases s with a | c
  · obtain ⟨t, -, rfl⟩ := hs
    show (hseg t).im = 0
    simp [hseg]
  · exact c.elim0

end PlanarAlgebra.DiamCross

namespace PlanarAlgebra

open DiamCross in
/-- The horizontal diameter of the diameter tangle `DiamCross.diamTangle`, a distinguished curve
crossing its string once, at the centre, transversally (Jones §2.11: the crossing becomes a
`2`-box of the honest tangle).
Catalogue: qt-def-distinguished-curve-in-a-labelled-tangle. -/
def diamCross_prepWitness : PlanarTangle.DistinguishedCurves diamTangle where
  curves := hCurves
  ends := by
    rintro ⟨a, b⟩
    have e : hCurves.endpoint (a, b) = ((-1 + 2 * bif b then 1 else 0 : ℝ) : ℂ) := rfl
    rw [e]
    refine ⟨?_, ?_⟩
    · cases b <;> norm_num
    · rw [show diamTangle.diagram.marks 0 = {⟨0, -1⟩, ⟨0, 1⟩} from rfl]
      cases b <;> simp [Complex.ext_iff]
  interior := by
    rintro z ⟨hz, hne⟩
    obtain ⟨s, hs⟩ := mem_iUnion.1 hz
    rcases s with a | c
    · obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hs
      refine ⟨?_, ?_⟩
      swap
      · simp only [mem_iUnion, not_exists]
        exact fun i => (Fin.cast diamTangle_n i).elim0
      rw [mem_ball_iff_sq _ _ zero_le_one]
      rcases ht0.eq_or_lt with rfl | ht0
      · exact absurd ⟨(a, false), rfl⟩ hne
      rcases ht1.eq_or_lt with rfl | ht1
      · exact absurd ⟨(a, true), rfl⟩ hne
      show (-1 + 2 * t - 0) ^ 2 + (0 - 0) ^ 2 < 1 ^ 2
      nlinarith
    · exact c.elim0
  finite := by
    refine (Set.finite_singleton (0 : ℂ)).subset fun z ⟨h1, h2⟩ => ?_
    rw [diamTangle_curves] at h2
    have hre : z.re = 0 := vCurves_support_re h2
    exact Complex.ext hre (hCurves_support_im h1)
  transversal := by
    rintro (a | c) (a' | c') t t' - - -
    · have h1 : deriv (hCurves.curve (.inl a)) t = 2 := (hasDerivAt_hseg t).deriv
      have h2 := deriv_of_eq_diamCurves _ diamTangle_curves a' t'
      rw [h1, h2]
      norm_num
    · exact (Fin.cast diamTangle_l c').elim0
    · exact c.elim0
    · exact c.elim0

end PlanarAlgebra

namespace PlanarAlgebra

open DiamCross PrincipalGraphTest

namespace PrincipalGraphTest

/-- The diameter `1`-tangle labelled in `L` (it has no internal discs). Test datum. -/
def diamLabelled (L : ℕ → Type*) : LabelledPlanarTangle L :=
  ⟨diamTangle, fun i => Fin.elim0 (Fin.cast diamTangle_n i)⟩

/-- The class of the diameter `1`-tangle in `T₁(L)`. Test datum. -/
def diamClass (L : ℕ → Type*) : TangleClasses L 1 :=
  Quot.mk _ ⟨diamLabelled L, rfl, fun h => absurd h one_ne_zero⟩

end PrincipalGraphTest

variable {K : Type*} [Field K] {V : Colour → Type*} [∀ c, AddCommGroup (V c)]
  [∀ c, Module K (V c)]

/-- The diameter `1`-tangle is not a Jones tangle `E₁ ∈ P₂` (its outer colour is `1`, not `2`):
`IsJonesTangle` is not constantly true. Constantly false is not excluded here (no Jones tangle is
built in the library).
Catalogue: qt-def-principal-graph. -/
theorem not_isJonesTangle_two_diamTangle : ¬PlanarTangle.IsJonesTangle 2 diamTangle := fun h => by
  have h1 : diamTangle.diagram.colour 0 = 2 := h.2.2.1
  have h2 : diamTangle.diagram.colour 0 = 1 := rfl
  omega

/-- The diameter `1`-tangle is not its own dual, unlabelled or labelled (`T̃` has one string more
than `T`): `IsDual` and `LabelledPlanarTangle.IsDual` are not constantly true.
Catalogue: qt-con-the-tangle-t-dual-to-a-tangle-t. -/
theorem not_isDual_diamTangle :
    ¬PlanarTangle.IsDual diamTangle diamTangle ∧
      ¬LabelledPlanarTangle.IsDual (diamLabelled fun _ => Bool)
        (diamLabelled (dualLabels fun _ => Bool)) :=
  ⟨PlanarTangle.not_isDual_self _, fun h => PlanarTangle.not_isDual_self diamTangle h.1⟩

/-- `L̃₀` is empty and `L̃₁ = L₀`: for `L = Bool` everywhere `L̃₁` has two distinct labels, so
`dualLabels` is neither constantly empty nor constantly a point.
Catalogue: qt-con-the-tangle-t-dual-to-a-tangle-t. -/
theorem dualLabels_bool :
    IsEmpty (dualLabels (fun _ => Bool) 0) ∧ Nontrivial (dualLabels (fun _ => Bool) 1) :=
  ⟨inferInstanceAs (IsEmpty PEmpty), inferInstanceAs (Nontrivial Bool)⟩

/-- In the zero planar algebra every value is `0`, so `0 · 0 = 0` in `P₂`: `IsProduct` is not
constantly false (constantly true is not excluded: `zeroPA` is the only planar algebra built).
Catalogue: qt-def-principal-graph. -/
theorem isProduct_zeroPA : IsProduct (zeroPA ℚ) 2 () () () :=
  fun _ _ _ _ _ => heq_of_eq (Subsingleton.elim _ _)

/-- In the zero planar algebra `0 ∈ P₂` is the inclusion of `0 ∈ P₁`: `IsInclusion` is not
constantly false (constantly true is not excluded here).
Catalogue: qt-def-principal-graph. -/
theorem isInclusion_zeroPA : IsInclusion (zeroPA ℚ) 1 () () :=
  fun _ _ _ _ _ => heq_of_eq (Subsingleton.elim _ _)

/-- In the zero planar algebra the Jones projection `E₁ ∈ P₂` is `0`: `IsJonesValue` is not
constantly false (constantly true is not excluded here).
Catalogue: qt-def-principal-graph. -/
theorem isJonesValue_zeroPA : IsJonesValue (zeroPA ℚ) 2 () :=
  fun _ _ _ => heq_of_eq (Subsingleton.elim _ _)

/-- In the zero planar algebra the basic ideal `I₂` is `⊥`, its junk value too: every space is
`0`, and no planar algebra of the library separates the true value from `⊥`.
Catalogue: qt-def-principal-graph. -/
theorem basicIdeal_zeroPA : basicIdeal (zeroPA ℚ) 0 2 = ⊥ :=
  eq_bot_iff.2 fun x _ => (Submodule.mem_bot ℚ).2 (Subsingleton.elim _ _)

/-- In the zero planar algebra the corner space `p P₁ q` is `⊥`, its junk value too.
Catalogue: qt-def-principal-graph. -/
theorem cornerSpace_zeroPA : cornerSpace (zeroPA ℚ) 0 0 () () = ⊥ :=
  eq_bot_iff.2 fun x _ => (Submodule.mem_bot ℚ).2 (Subsingleton.elim _ _)

/-- Every edge multiplicity of a principal graph of the zero planar algebra is `0`, the junk value
too (every corner space is `0`).
Catalogue: qt-def-principal-graph. -/
theorem principalGraphOf_zeroPA (j : ℕ) (M : ∀ _ : ℕ, Set Unit) (a b : Σ k, M k) :
    principalGraphOf (zeroPA ℚ) j M a b = 0 := by
  unfold principalGraphOf
  split_ifs <;> first | exact Module.finrank_zero_of_subsingleton | rfl

/-- In `Γ'_P` of the zero planar algebra the level-`1` and level-`2` vertices are joined by `0`
edges, the junk value too.
Catalogue: qt-def-dual-principal-graph. -/
theorem dualPrincipalGraph_zeroPA_edge :
    dualPrincipalGraph (zeroPA ℚ) (fun _ => univ) ⟨1, ⟨(), mem_univ _⟩⟩ ⟨2, ⟨(), mem_univ _⟩⟩ =
      0 :=
  principalGraphOf_zeroPA 1 _ _ _

/-- `e` is `1` on the even triple `(1, 2, 3)` and `0` on the odd triple `(2, 1, 3)`: not the zero
function (nor a nonzero constant).
Catalogue: qt-con-the-a4-even-orbit-3-box-and-its-map-to-the-homfly-planar-alg. -/
theorem a4EvenOrbitBox_even_odd :
    a4EvenOrbitBox ℚ ![0, 1, 2] = 1 ∧ a4EvenOrbitBox ℚ ![1, 0, 2] = 0 := by
  unfold a4EvenOrbitBox
  exact ⟨if_pos mem_evenTriples_id, if_neg not_mem_evenTriples_swap⟩

/-- `H ↦ e - ½ · t` takes the value `1` at the even triple `(1, 2, 3)` (spins not all the same)
and `-1` at the constant triple `(1, 1, 1)`: neither `0` nor any constant.
Catalogue: qt-con-the-a4-even-orbit-3-box-and-its-map-to-the-homfly-planar-alg. -/
theorem a4EvenOrbitLabel_even_const :
    a4EvenOrbitLabel ℚ 3 ⟨rfl⟩ ![0, 1, 2] = 1 ∧ a4EvenOrbitLabel ℚ 3 ⟨rfl⟩ ![0, 0, 0] = -1 :=
  ⟨by simp [a4EvenOrbitLabel, a4EvenOrbitBox, mem_evenTriples_id], a4EvenOrbitLabel_const⟩

/-- `P(H)` has no label in colour `2` and the label `H` in colour `3`: `ThreeBoxLabels` is neither
constantly empty nor constantly a point.
Catalogue: qt-con-the-a4-even-orbit-3-box-and-its-map-to-the-homfly-planar-alg. -/
theorem threeBoxLabels_two_three : IsEmpty (ThreeBoxLabels 2) ∧ ¬IsEmpty (ThreeBoxLabels 3) :=
  ⟨⟨fun h => absurd h.down (by norm_num)⟩, fun h => h.false ⟨rfl⟩⟩

/-- The `A₄` map sends the basis element of the diameter `1`-tangle (no `H`-boxes) to a nonzero
element: it is not the zero map.
Catalogue: qt-con-the-a4-even-orbit-3-box-and-its-map-to-the-homfly-planar-alg. -/
theorem a4EvenOrbitMap_diamClass_ne_zero :
    a4EvenOrbitMap ℚ 1 (MonoidAlgebra.single (diamClass ThreeBoxLabels) 1) ≠ 0 := by
  intro h
  first
  | exact one_ne_zero (MonoidAlgebra.single_eq_zero.1 ((MonoidAlgebra.mapDomainLinearMap_single
      (R := ℚ) _ (1 : ℚ) (diamClass ThreeBoxLabels)).symm.trans h))
  | exact one_ne_zero (MonoidAlgebra.single_eq_zero.1 (by simpa [a4EvenOrbitMap] using h))

/-- `B_p` is Mathlib's `Submodule.span` of the values of the decorated disc-free tangles, i.e.
the least subspace of `P_m` containing them.
Catalogue: qt-con-the-subalgebra-b-p. -/
theorem fixedLabelTemperleyLieb_span_agreement (P : PlanarAlgebra K V) (p : V (.pos 0)) (m : ℕ) :
    let B := {v : V (Colour.ofNat m) | ∃ (T S : PlanarTangle) (x : ∀ i : Fin S.diagram.n,
      V (S.discColour i.succ)), T.diagram.n = 0 ∧ T.diagram.colour 0 = m ∧
      S.discColour 0 = Colour.ofNat m ∧ T.IsDecoration S ∧
      (∀ i, S.discColour i.succ = .pos 0 ∧ x i ≍ p) ∧ P.Z S x ≍ v}
    P.fixedLabelTemperleyLieb p m = Submodule.span K B ∧
      ∀ N : Submodule K (V (Colour.ofNat m)), P.fixedLabelTemperleyLieb p m ≤ N ↔ B ⊆ N := by
  intro B
  exact ⟨rfl, fun N => Submodule.span_le⟩

end PlanarAlgebra

namespace PlanarAlgebra

open DiamCross PrincipalGraphTest

/-- The diameter `1`-tangle with no distinguished curves is its own honest tangle (outer `*` at
`-1`, no inputs, `u = 1`, `u' = 2` in `ℚ`); with the horizontal diameter as distinguished curve it
is not: that curve crosses the string at the centre, so the honest tangle has one new `2`-box,
and the disc-free diameter tangle has none. `IsHonest` is neither constantly true nor constantly
false.
Catalogue: qt-con-honest-tangle-associated-to-a-distinguished-curve-tangle-and. -/
theorem isHonest_diam_empty_not_cross :
    @PlanarTangle.IsHonest (fun _ => ℚ) diamTangle (emptyDistinguished diamTangle) (-1)
        (fun _ => 0) 1 2 diamTangle (fun _ => 0) ∧
      ¬@PlanarTangle.IsHonest (fun _ => ℚ) diamTangle diamCross_prepWitness (-1)
        (fun _ => 0) 1 2 diamTangle (fun _ => 0) := by
  constructor
  · refine PlanarTangle.isHonest_empty_self diamTangle (-1) ⟨by simp, ?_⟩ (fun _ => ?_) _ 1 2
    · rw [show diamTangle.diagram.marks 0 = {⟨0, -1⟩, ⟨0, 1⟩} from rfl]
      simp [Complex.ext_iff]
    · show (-1 : ℂ) ∈ sphere 0 1 ∩ {z : ℂ | z.re < 0}
      exact ⟨by simp, by norm_num⟩
  · intro h
    have hn := h.1
    have h0 : (0 : ℂ) ∈
        diamCross_prepWitness.curves.support ∩ diamTangle.diagram.curves.support := by
      refine ⟨Set.mem_iUnion.2 ⟨.inl ⟨0, Nat.one_pos⟩, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩,
        Set.mem_iUnion.2 ⟨.inl ⟨0, Nat.one_pos⟩, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩⟩
      · show hseg (1 / 2) = 0
        norm_num [hseg]
      · show vseg (-1) 2 (1 / 2) = 0
        norm_num [vseg, Complex.ext_iff]
    have hpos := (Set.ncard_pos diamCross_prepWitness.finite).2 ⟨0, h0⟩
    omega

section BaseLevel

variable {K : Type*} [Field K] {V : Colour → Type*} [∀ c, AddCommGroup (V c)]
  [∀ c, Module K (V c)]

/-- Every edge multiplicity at a vertex below level `j` is `0`: `cornerSpace` is `⊥` there. -/
theorem PrincipalGraphTest.principalGraphOf_eq_zero_of_lt (P : PlanarAlgebra K V) (j : ℕ)
    (M : ∀ k, Set (V (Colour.ofNat k))) (a b : Σ k, M k) (h : a.1 < j ∨ b.1 < j) :
    P.principalGraphOf j M a b = 0 := by
  obtain ⟨k, p⟩ := a
  obtain ⟨l, q⟩ := b
  dsimp only at h
  dsimp only [principalGraphOf]
  split_ifs with h1 h2
  · rw [cornerSpace, if_neg (by omega)]
    exact Module.finrank_zero_of_subsingleton
  · rw [cornerSpace, if_neg (by omega)]
    exact Module.finrank_zero_of_subsingleton
  · rfl

/-- A scalar passes through a heterogeneous equality along an equality of colours. -/
theorem PrincipalGraphTest.smul_heq_of_heq {a b : Colour} (h : a = b) (r : K) (u : V a)
    (v : V b) (huv : u ≍ v) : r • u ≍ r • v := by
  subst h
  cases eq_of_heq huv
  rfl

/-- The discs of a multiplication tangle of positive colour carry the colour of `P_k`. -/
theorem PrincipalGraphTest.discColour_of_isMultiplication {n : ℕ} {T : PlanarTangle}
    (hT : T.IsMultiplication (n + 1)) (i : Fin (T.diagram.n + 1)) :
    T.discColour i = Colour.ofNat (n + 1) := by
  unfold PlanarTangle.discColour
  rw [hT.2.1 i]
  rfl

/-- A scalar on the right factor passes to the product. -/
theorem PrincipalGraphTest.isProduct_smul_right (P : PlanarAlgebra K V) (n : ℕ) (c : K)
    (hc : c ≠ 0) {x y z : V (Colour.ofNat (n + 1))} (h : P.IsProduct (n + 1) x y z) :
    P.IsProduct (n + 1) x (c • y) (c • z) := by
  intro T w hT hB hw
  have hcol := PrincipalGraphTest.discColour_of_isMultiplication hT
  let i1 : Fin T.diagram.n := ⟨1, by rw [hT.1]; omega⟩
  have key := h T (Function.update w i1 (c⁻¹ • w i1)) hT hB fun i => by
    refine ⟨fun hi => ?_, fun hi => ?_⟩
    · rw [Function.update_of_ne (fun e => by rw [e] at hi; exact absurd hi one_ne_zero)]
      exact (hw i).1 hi
    · obtain rfl : i = i1 := Fin.ext hi
      rw [Function.update_self]
      have := PrincipalGraphTest.smul_heq_of_heq (hcol i1.succ) c⁻¹ _ _ ((hw i1).2 rfl)
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  have hw' : w = Function.update (Function.update w i1 (c⁻¹ • w i1)) i1
      (c • (c⁻¹ • w i1)) := by
    rw [Function.update_idem, smul_smul, mul_inv_cancel₀ hc, one_smul, Function.update_eq_self]
  rw [hw', MultilinearMap.map_update_smul, Function.update_idem]
  exact PrincipalGraphTest.smul_heq_of_heq (hcol 0) c _ _ key

/-- A scalar on the left factor passes to the product. -/
theorem PrincipalGraphTest.isProduct_smul_left (P : PlanarAlgebra K V) (n : ℕ) (c : K)
    (hc : c ≠ 0) {x y z : V (Colour.ofNat (n + 1))} (h : P.IsProduct (n + 1) x y z) :
    P.IsProduct (n + 1) (c • x) y (c • z) := by
  intro T w hT hB hw
  have hcol := PrincipalGraphTest.discColour_of_isMultiplication hT
  let i0 : Fin T.diagram.n := ⟨0, by rw [hT.1]; omega⟩
  have key := h T (Function.update w i0 (c⁻¹ • w i0)) hT hB fun i => by
    refine ⟨fun hi => ?_, fun hi => ?_⟩
    · obtain rfl : i = i0 := Fin.ext hi
      rw [Function.update_self]
      have := PrincipalGraphTest.smul_heq_of_heq (hcol i0.succ) c⁻¹ _ _ ((hw i0).1 rfl)
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
    · rw [Function.update_of_ne (fun e => by rw [e] at hi; exact absurd hi zero_ne_one)]
      exact (hw i).2 hi
  have hw' : w = Function.update (Function.update w i0 (c⁻¹ • w i0)) i0
      (c • (c⁻¹ • w i0)) := by
    rw [Function.update_idem, smul_smul, mul_inv_cancel₀ hc, one_smul, Function.update_eq_self]
  rw [hw', MultilinearMap.map_update_smul, Function.update_idem]
  exact PrincipalGraphTest.smul_heq_of_heq (hcol 0) c _ _ key

/-- For `c ≠ 0`, the basic ideal `I_{k+2}` is unchanged when the Jones value `E` is replaced by
`c • E` (so by the printed idempotent `e = δ⁻¹ • E` when `δ ≠ 0`).
Catalogue: qt-def-principal-graph. -/
theorem basicIdeal_smul_jonesValue (P : PlanarAlgebra K V) (j k : ℕ) (hj : j ≤ k) (c : K)
    (hc : c ≠ 0) :
    Submodule.span K {z | ∃ (x y : V (Colour.ofNat (k + 1)))
      (x' y' E w : V (Colour.ofNat (k + 2))), x ∈ P.subspaceJK j (k + 1) ∧
      y ∈ P.subspaceJK j (k + 1) ∧ P.IsInclusion (k + 1) x x' ∧ P.IsInclusion (k + 1) y y' ∧
      P.IsJonesValue (k + 2) E ∧ P.IsProduct (k + 2) x' (c • E) w ∧ P.IsProduct (k + 2) w y' z} =
      P.basicIdeal j (k + 2) := by
  rw [basicIdeal, if_pos hj]
  apply le_antisymm
  · refine Submodule.span_le.2 fun z ⟨x, y, x', y', E, w, hx, hy, hx', hy', hE, h1, h2⟩ => ?_
    have h1' := PrincipalGraphTest.isProduct_smul_right P (k + 1) c⁻¹ (inv_ne_zero hc) h1
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at h1'
    have h2' := PrincipalGraphTest.isProduct_smul_left P (k + 1) c⁻¹ (inv_ne_zero hc) h2
    have hz : z = c • (c⁻¹ • z) := by rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
    rw [hz]
    exact Submodule.smul_mem _ c
      (Submodule.subset_span ⟨x, y, x', y', E, _, hx, hy, hx', hy', hE, h1', h2'⟩)
  · refine Submodule.span_le.2 fun z ⟨x, y, x', y', E, w, hx, hy, hx', hy', hE, h1, h2⟩ => ?_
    have h1' := PrincipalGraphTest.isProduct_smul_right P (k + 1) c hc h1
    have h2' := PrincipalGraphTest.isProduct_smul_left P (k + 1) c hc h2
    have hz : z = c⁻¹ • (c • z) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [hz]
    exact Submodule.smul_mem _ c⁻¹
      (Submodule.subset_span ⟨x, y, x', y', E, _, hx, hy, hx', hy', hE, h1', h2'⟩)

/-- For `c ≠ 0`, clause (i) of `IsPrincipalFamily` (`p P_{j,k} E = 0`) is unchanged when the
Jones value `E` is replaced by `c • E`.
Catalogue: qt-def-principal-graph. -/
theorem jonesClause_smul_iff (P : PlanarAlgebra K V) (j k : ℕ) (c : K) (hc : c ≠ 0)
    (p : V (Colour.ofNat (k + 1))) :
    (∀ x ∈ P.subspaceJK j (k + 1), ∀ E w z, P.IsJonesValue (k + 1) E →
        P.IsProduct (k + 1) p x w → P.IsProduct (k + 1) w E z → z = 0) ↔
      ∀ x ∈ P.subspaceJK j (k + 1), ∀ E w z, P.IsJonesValue (k + 1) E →
        P.IsProduct (k + 1) p x w → P.IsProduct (k + 1) w (c • E) z → z = 0 := by
  constructor
  · intro h x hx E w z hE h1 h2
    have h2' := PrincipalGraphTest.isProduct_smul_right P k c⁻¹ (inv_ne_zero hc) h2
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at h2'
    exact (smul_eq_zero.1 (h x hx E w _ hE h1 h2')).resolve_left (inv_ne_zero hc)
  · intro h x hx E w z hE h1 h2
    exact (smul_eq_zero.1 (h x hx E w _ hE h1
      (PrincipalGraphTest.isProduct_smul_right P k c hc h2))).resolve_left hc

end BaseLevel

end PlanarAlgebra
