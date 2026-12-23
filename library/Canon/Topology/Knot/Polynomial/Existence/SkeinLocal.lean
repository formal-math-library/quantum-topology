import Canon.Topology.Knot.Polynomial.Existence.ReadOff
import Canon.Topology.Knot.Polynomial.Existence.Disc
import Canon.Topology.Knot.Polynomial.Existence.SkeinCore

/-!
# What a skein triple looks like inside its disc

For the two crossed diagrams of a skein triple the disc is layered: one over arc and one under
arc pass through the crossing.  For the smoothed diagram the disc holds two arcs and no crossing
at all.  To see the latter, suppose first that there is a double point in the interior.  Then two
branches lie in a single simple arc of the smoothing, and two injective curves through a common
point of an arc have a whole interval of it in common.  This yields infinitely many double points,
which is impossible for a diagram.  A double point on the rim, on the other hand, would already
belong to the crossed diagram, since the diagrams coincide there.

It follows that a single interval between two exits from the interior of the disc traces each arc
of the smoothing, as no closed curve embeds in an arc.
-/

open Set Function Topology

namespace Khovanov.PlaneDiagram.sa

variable {D : PlaneDiagram}
variable {K : Set (ℝ × ℝ)}

/-- Closed discs in the plane are closed subsets. -/
lemma isClosed_of_disc (disc : CurveDiagram.IsClosedDisc (ℝ × ℝ) K) :
    IsClosed K := by
  obtain ⟨ψ, emb, rfl⟩ := disc
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact (isCompact_range emb.continuous).isClosed

/-- Each component has a continuous projection to the plane. -/
lemma cont (P : PlaneDiagram) (i : Fin P.n) :
    Continuous (fun x => (P.toFun i x).1) :=
  (P.smooth i).continuous.fst

/-- Integers are periods of every component. -/
lemma toFun_add_int (P : PlaneDiagram) (i : Fin P.n) (x : ℝ) (n : ℤ) :
    P.toFun i (x + n) = P.toFun i x := by
  simpa only [mul_one] using (P.periodic i).int_mul n x

/-- Between the times `p` and `q` the component `i` stays in the interior of `W`, while at `p` and
at `q` it is not in the interior. -/
def ExitIvl (P : PlaneDiagram) (W : Set (ℝ × ℝ)) (i : Fin P.n) (p q : ℝ) : Prop :=
  p < q ∧ (P.toFun i p).1 ∉ interior W ∧
    (P.toFun i q).1 ∉ interior W ∧ ∀ x ∈ Ioo p q, (P.toFun i x).1 ∈ interior W

variable {j : Fin D.n} {p q : ℝ}

/-- Two exit intervals that share an inner time coincide. -/
lemma ExitIvl.eq {p' q' x : ℝ} (I : ExitIvl D K j p q) (J : ExitIvl D K j p' q')
    (hx : x ∈ Ioo p q) (hx' : x ∈ Ioo p' q') : p = p' ∧ q = q' := by
  have inside : ∀ a b c d : ℝ, ExitIvl D K j a b → ExitIvl D K j c d →
      x ∈ Ioo a b → x ∈ Ioo c d → c ≤ a ∧ b ≤ d := by
    intro a b c d U V hU hV
    constructor
    · by_contra! hac
      exact V.2.1 (U.2.2.2 c ⟨hac, hV.1.trans hU.2⟩)
    · by_contra! hdb
      exact V.2.2.1 (U.2.2.2 d ⟨hU.1.trans hV.2, hdb⟩)
  obtain ⟨h₁, h₂⟩ := inside _ _ _ _ I J hx hx'
  obtain ⟨h₃, h₄⟩ := inside _ _ _ _ J I hx' hx
  exact ⟨h₃.antisymm h₁, h₂.antisymm h₄⟩

/-- A translate of an exit interval by an integer is an exit interval. -/
lemma ExitIvl.shift (I : ExitIvl D K j p q) (n : ℤ) :
    ExitIvl D K j (p + n) (q + n) := by
  refine ⟨by linarith [I.1], ?_, ?_, ?_⟩
  · simpa only [toFun_add_int] using I.2.1
  · simpa only [toFun_add_int] using I.2.2.1
  · rintro x ⟨hpx, hxq⟩
    have same : D.toFun j x = D.toFun j (x - n) := by
      rw [← toFun_add_int D j (x - n) n, sub_add_cancel]
    rw [same]
    exact I.2.2.2 _ ⟨by linarith, by linarith⟩

/-- If the ends of an exit interval project to distinct points, its length is less than one
period. -/
lemma ExitIvl.lt (I : ExitIvl D K j p q)
    (apart : (D.toFun j p).1 ≠ (D.toFun j q).1) : q < p + 1 := by
  by_contra! long
  have loop : D.toFun j (p + 1) = D.toFun j p := D.periodic j p
  obtain rfl | short := long.eq_or_lt
  · exact apart (by rw [loop])
  · refine I.2.1 ?_
    rw [← loop]
    exact I.2.2.2 (p + 1) ⟨by linarith, short⟩

/-- During an exit interval, its two ends included, the component lies in the closed set `K`. -/
lemma ExitIvl.mem_K (I : ExitIvl D K j p q) (cK : IsClosed K) {x : ℝ}
    (hx : x ∈ Icc p q) : (D.toFun j x).1 ∈ K := by
  have lim : x ∈ closure (Ioo p q) := by
    rw [closure_Ioo I.1.ne]
    exact hx
  have stays : MapsTo (fun y => (D.toFun j y).1) (Ioo p q) K :=
    fun y hy => interior_subset (s := K) (I.2.2.2 y hy)
  have far := map_mem_closure (cont D j) lim stays
  exact cK.closure_subset far

/-- A time of an exit interval at which the component is in the interior is not an end. -/
lemma ExitIvl.mem_Ioo (I : ExitIvl D K j p q) {x : ℝ} (hx : x ∈ Icc p q)
    (inn : (D.toFun j x).1 ∈ interior K) : x ∈ Ioo p q := by
  have hp : p ≠ x := fun e => I.2.1 (by rwa [e])
  have hq : x ≠ q := fun e => I.2.2.1 (by rwa [← e])
  exact ⟨hx.1.lt_of_ne hp, hx.2.lt_of_ne hq⟩

/-- Whenever the picture touches the rim of `W`, it is outside `W` at arbitrarily close times. -/
def RimExits (P : PlaneDiagram) (W : Set (ℝ × ℝ)) : Prop :=
  ∀ i x, (P.toFun i x).1 ∈ frontier W →
    ∀ r > 0, ∃ y ∈ Ioo (x - r) (x + r), (P.toFun i y).1 ∉ W

/-- If only finitely many points of the picture are on the rim, then around any time there is a
punctured interval during which the component is off the rim. -/
lemma eventually_not_rim (few : (D.image ∩ frontier K).Finite) (i : Fin D.n) (x : ℝ) :
    ∃ r > 0, ∀ y ∈ Ioo (x - r) (x + r), y ≠ x → (D.toFun i y).1 ∉ frontier K := by
  obtain ⟨r, r0, inj⟩ := _root_.Khovanov.a5s.proj_injOn_near D i x
  have finT :
      {y | y ∈ Icc (x - r) (x + r) ∧ y ≠ x ∧ (D.toFun i y).1 ∈ frontier K}.Finite := by
    refine .of_finite_image (few.subset ?_) (inj.mono fun _ hy => hy.1)
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨mem_iUnion.2 ⟨i, y, rfl⟩, hy.2.2⟩
  obtain ⟨e, e0, miss⟩ :=
    Metric.isOpen_iff.1 finT.isClosed.isOpen_compl x fun h => h.2.1 rfl
  refine ⟨min e r, lt_min e0 r0, ?_⟩
  rintro y ⟨below, above⟩ ne rim
  have m₁ := min_le_left e r
  have m₂ := min_le_right e r
  have near : y ∈ Metric.ball x e := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  exact miss near ⟨⟨by linarith, by linarith⟩, ne, rim⟩

/-- For a short while after the end of an exit interval the component is off `K`. -/
lemma ExitIvl.beyond_right (I : ExitIvl D K j p q) (cK : IsClosed K)
    (few : (D.image ∩ frontier K).Finite) (exits : RimExits D K) :
    ∃ r > 0, ∀ x ∈ Ioo q (q + r), (D.toFun j x).1 ∉ K := by
  obtain ⟨r, r0, off⟩ := eventually_not_rim few j q
  refine ⟨r, r0, fun x hx xK => ?_⟩
  have rim : ∀ y, (D.toFun j y).1 ∈ K → (D.toFun j y).1 ∉ interior K →
      (D.toFun j y).1 ∈ frontier K := by
    intro y yK yI
    rw [cK.frontier_eq]
    exact ⟨yK, yI⟩
  -- after `q` the rim is missed, so a point in `K` is an interior point
  have deep : ∀ y ∈ Ioo q (q + r), (D.toFun j y).1 ∈ K →
      (D.toFun j y).1 ∈ interior K := by
    intro y hy yK
    by_contra yI
    exact off y ⟨by linarith [hy.1], hy.2⟩ hy.1.ne' (rim y yK yI)
  -- the picture also leaves `K` near `q`, which can only happen after `q`
  obtain ⟨z, hz, zK⟩ := exits j q (rim q (I.mem_K cK ⟨I.1.le, le_refl q⟩) I.2.2.1)
    (min r (q - p)) (lt_min r0 (sub_pos.2 I.1))
  have m₁ := min_le_left r (q - p)
  have m₂ := min_le_right r (q - p)
  have late : q < z := by
    by_contra! early
    exact zK (I.mem_K cK ⟨by linarith [hz.1], early⟩)
  have sides : Ioo q (q + r) ⊆ (fun y => (D.toFun j y).1) ⁻¹' interior K ∪
      (fun y => (D.toFun j y).1) ⁻¹' Kᶜ := by
    intro y hy
    by_cases yK : (D.toFun j y).1 ∈ K
    · exact Or.inl (deep y hy yK)
    · exact Or.inr yK
  -- an interval cannot be divided in this way
  obtain ⟨y, -, yI, yO⟩ := isPreconnected_Ioo _ _ (isOpen_interior.preimage (cont D j))
    (cK.isOpen_compl.preimage (cont D j)) sides ⟨x, hx, deep x hx xK⟩
    ⟨z, ⟨late, by linarith [hz.2]⟩, zK⟩
  have yI' : (D.toFun j y).1 ∈ interior K := yI
  have yO' : (D.toFun j y).1 ∉ K := yO
  exact yO' (interior_subset yI')

/-- Two points of the link over the same point of the plane coincide, unless that point is a
double point. -/
lemma toFun_eq_of_proj {i : Fin D.n} {x y : ℝ}
    (above : (D.toFun j x).1 = (D.toFun i y).1)
    (single : (D.toFun j x).1 ∉ D.crossings) : D.toFun j x = D.toFun i y :=
  not_not.1 fun differ => single ⟨j, i, x, y, rfl, above.symm, differ⟩

/-- Suppose that the picture in `K` is made of two arcs which do not meet on the rim, and that
every double point in `K` is an interior point.  Then the picture leaves `K` wherever it touches
the rim. -/
lemma rimExits_of_arcs (cK : IsClosed K)
    (deep : ∀ z ∈ D.crossings ∩ K, z ∈ interior K)
    {e : Fin 2 → Fin D.n} {lo hi : Fin 2 → ℝ}
    (arc : ∀ i, D.IsArcIn K (e i) (lo i) (hi i))
    (cover : D.image ∩ K = ⋃ i, (fun x => (D.toFun (e i) x).1) '' Icc (lo i) (hi i))
    (apart : ∀ i i', i ≠ i' → ∀ z ∈ frontier K,
      z ∈ (fun x => (D.toFun (e i) x).1) '' Icc (lo i) (hi i) →
        z ∉ (fun x => (D.toFun (e i') x).1) '' Icc (lo i') (hi i')) :
    RimExits D K := by
  intro k x onRim r r0
  have simple : ∀ z ∈ frontier K, z ∉ D.crossings := by
    intro z zF zC
    exact zF.2 (deep z ⟨zC, cK.frontier_subset zF⟩)
  have found : ∀ z ∈ D.image ∩ K,
      ∃ i, ∃ y ∈ Icc (lo i) (hi i), (D.toFun (e i) y).1 = z := by
    intro z hz
    rw [cover, mem_iUnion] at hz
    exact hz
  obtain ⟨i, y, hy, above⟩ :=
    found (D.toFun k x).1 ⟨mem_iUnion.2 ⟨k, x, rfl⟩, cK.frontier_subset onRim⟩
  have yRim : (D.toFun (e i) y).1 ∈ frontier K := by
    rw [above]
    exact onRim
  have tip : y = lo i ∨ y = hi i := by
    by_contra! mid
    exact yRim.2 ((arc i).2.2.2.2.1 y
      ⟨hy.1.lt_of_ne mid.1.symm, hy.2.lt_of_ne mid.2⟩)
  obtain ⟨rfl, m, rfl⟩ := D.eq _ _ _ _ (toFun_eq_of_proj above (simple _ yRim))
  -- near `y` the component avoids every closed set that it avoids at `y`
  have avoid : ∀ C : Set (ℝ × ℝ), IsClosed C → (D.toFun (e i) y).1 ∉ C →
      ∀ᶠ v in 𝓝 y, (D.toFun (e i) v).1 ∉ C := by
    intro C shut away
    have nb : (fun v => (D.toFun (e i) v).1) ⁻¹' Cᶜ ∈ 𝓝 y :=
      (shut.isOpen_compl.preimage (cont D (e i))).mem_nhds away
    filter_upwards [nb] with v hv using hv
  have arcs : ∀ᶠ v in 𝓝 y, ∀ i', i' ≠ i → (D.toFun (e i) v).1 ∉
      (fun x => (D.toFun (e i') x).1) '' Icc (lo i') (hi i') := by
    refine Filter.eventually_all.2 fun i' => ?_
    by_cases same : i' = i
    · exact Filter.Eventually.of_forall fun v ne => absurd same ne
    · have shut : IsClosed ((fun x => (D.toFun (e i') x).1) '' Icc (lo i') (hi i')) :=
        (isCompact_Icc.image (cont D (e i'))).isClosed
      exact (avoid _ shut
        (apart i i' (Ne.symm same) _ yRim ⟨y, hy, rfl⟩)).mono fun v hv _ => hv
  have plain := avoid D.crossings D.finite.isClosed (simple _ yRim)
  obtain ⟨δ, δ0, close⟩ := Metric.eventually_nhds_iff.1 (arcs.and plain)
  obtain ⟨d, d0, dδ, dr, dp⟩ :
      ∃ d : ℝ, 0 < d ∧ d < δ ∧ d < r ∧ hi i + d < lo i + 1 := by
    obtain ⟨d, d0, hd⟩ :=
      exists_between (lt_min δ0 (lt_min r0 (sub_pos.2 (arc i).2.1)))
    simp only [lt_min_iff] at hd
    exact ⟨d, d0, hd.1, hd.2.1, by linarith [hd.2.2]⟩
  -- step by `d` out of the parameter interval, at whichever end `y` is
  obtain ⟨v, step, out⟩ :
      ∃ v, |v - y| ≤ d ∧ ∀ n : ℤ, v + n ∉ Icc (lo i) (hi i) := by
    obtain rfl | rfl := tip
    · refine ⟨lo i - d, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
      rintro n ⟨n₁, n₂⟩
      have whole : n ≤ 0 ∨ 1 ≤ n := by omega
      rcases whole with small | big
      · have : (n : ℝ) ≤ 0 := by exact_mod_cast small
        linarith
      · have : (1 : ℝ) ≤ n := by exact_mod_cast big
        linarith
    · refine ⟨hi i + d, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
      rintro n ⟨n₁, n₂⟩
      have whole : n ≤ -1 ∨ 0 ≤ n := by omega
      rcases whole with small | big
      · have : (n : ℝ) ≤ -1 := by exact_mod_cast small
        linarith
      · have : (0 : ℝ) ≤ n := by exact_mod_cast big
        linarith
  obtain ⟨back, ahead⟩ := abs_le.1 step
  refine ⟨v + m, ⟨by linarith, by linarith⟩, fun vK => ?_⟩
  rw [toFun_add_int] at vK
  have near : dist v y < δ := by
    rw [Real.dist_eq]
    exact step.trans_lt dδ
  obtain ⟨others, single⟩ := close near
  obtain ⟨i', z, hz, same⟩ :=
    found (D.toFun (e i) v).1 ⟨mem_iUnion.2 ⟨e i, v, rfl⟩, vK⟩
  obtain rfl | ne := eq_or_ne i' i
  · obtain ⟨-, n, rfl⟩ := D.eq _ _ _ _ (toFun_eq_of_proj same.symm single)
    exact out n hz
  · exact others i' ne ⟨z, hz, same⟩

/-! ### The diagram with the crossing -/

/-- Following a component forwards from a crossing, the leg stops where the interior is first
left. -/
lemma legExit_fwd {x b : ℝ} {z : ℝ × ℝ} (leg : D.LegExit K j x 1 z) (xb : x < b)
    (leaves : (D.toFun j b).1 ∉ interior K)
    (between : ∀ y ∈ Ioo x b, (D.toFun j y).1 ∈ interior K) :
    z = (D.toFun j b).1 := by
  obtain ⟨δ, δ0, final, out, inn⟩ := leg
  simp only [one_mul, SignType.coe_one] at final inn
  subst final
  rcases lt_trichotomy (x + δ) b with early | rfl | late
  · exact absurd (between (x + δ) ⟨by linarith, early⟩) out
  · rfl
  · exact absurd (by simpa using inn (b - x) ⟨by linarith, by linarith⟩) leaves

/-- Following a component backwards from a crossing, the leg stops where the interior was last
entered. -/
lemma legExit_bwd {x a : ℝ} {z : ℝ × ℝ} (leg : D.LegExit K j x (-1) z) (ax : a < x)
    (enters : (D.toFun j a).1 ∉ interior K)
    (between : ∀ y ∈ Ioo a x, (D.toFun j y).1 ∈ interior K) :
    z = (D.toFun j a).1 := by
  obtain ⟨δ, δ0, final, out, inn⟩ := leg
  simp only [← sub_eq_add_neg, neg_one_mul, SignType.coe_one, SignType.coe_neg] at final inn
  subst final
  rcases lt_trichotomy (x - δ) a with late | rfl | early
  · exact absurd (by simpa using inn (x - a) ⟨by linarith, by linarith⟩) enters
  · rfl
  · exact absurd (between (x - δ) ⟨early, by linarith⟩) out

/-- A stretch on which the projection of a component is injective lasts less than one period. -/
lemma lt_period (pq : p < q)
    (inj : InjOn (fun x => (D.toFun j x).1) (Icc p q)) : q < p + 1 := by
  by_contra! long
  have turn : D.toFun j (p + 1) = D.toFun j p := D.periodic j p
  have same : (D.toFun j (p + 1)).1 = (D.toFun j p).1 := by rw [turn]
  have start : p ∈ Icc p q := ⟨le_refl p, pq.le⟩
  have next : p + 1 ∈ Icc p q := ⟨by linarith, long⟩
  have absurdity : p + 1 = p := inj next start same
  linarith

/-- The picture around a smoothed crossing has two layers: the under arc, numbered `0`, and the over
arc, numbered `1`.  On the rim there are exactly the ends of the legs of both branches, and the two
arcs have no common point there. -/
lemma arcs_of_smoothing {c : ℝ × ℝ} {pos : Bool}
    {S : Set (ℝ × ℝ)} (smoothing : D.IsSmoothingAt c pos K S) :
    ∃ o s u t, D.IsCrossing c o s u t ∧
      ∃ (f g : SignType → ℝ × ℝ) (η : ∀ ε, Path (f ε) (g ε)),
        (∀ ε ∈ ({1, -1} : Set SignType),
          D.LegExit K o s ε (f ε) ∧
          D.LegExit K u t
            ((if pos then 1 else -1) * D.crossingSign o s u t * ε) (g ε) ∧
          Injective (η ε)) ∧
        Disjoint (range (η 1)) (range (η (-1))) ∧
        S ∩ K = range (η 1) ∪ range (η (-1)) ∧
        ∃ a₁ b₁ a₀ b₀, s ∈ Ioo a₁ b₁ ∧ t ∈ Ioo a₀ b₀ ∧
          D.HasLayersIn K (m := 2) ![u, o] ![a₀, a₁] ![b₀, b₁] ∧
          D.image ∩ frontier K = {f 1, g 1, f (-1), g (-1)} ∧
          f 1 ≠ g 1 ∧ f (-1) ≠ g (-1) ∧
          ∀ l l', l ≠ l' → ∀ w ∈ frontier K,
            w ∈ (fun r => (D.toFun (![u, o] l) r).1) ''
              Icc (![a₀, a₁] l) (![b₀, b₁] l) →
            w ∉ (fun r => (D.toFun (![u, o] l') r).1) ''
              Icc (![a₀, a₁] l') (![b₀, b₁] l') := by
  obtain ⟨-, deep, sole, -, -, o, s, u, t, cr, f, g, η, legs, disj, inside,
    a₁, b₁, a₀, b₀, hs, ht, pic, inj₁, inj₀, mid₁, mid₀, meet, rim⟩ := smoothing
  have up : a₁ < b₁ := hs.1.trans hs.2
  have lo : a₀ < b₀ := ht.1.trans ht.2
  -- both arcs begin and end on the rim
  have tips : ∀ w, w = (D.toFun o a₁).1 ∨ w = (D.toFun o b₁).1 ∨
      w = (D.toFun u a₀).1 ∨ w = (D.toFun u b₀).1 → w ∈ frontier K := by
    intro w hw
    have both : w ∈ D.image ∩ frontier K := by
      rw [rim]
      simpa only [mem_insert_iff, mem_singleton_iff] using hw
    exact both.2
  have ra₁ : (D.toFun o a₁).1 ∈ frontier K := tips _ (Or.inl rfl)
  have rb₁ : (D.toFun o b₁).1 ∈ frontier K := tips _ (Or.inr (Or.inl rfl))
  have ra₀ : (D.toFun u a₀).1 ∈ frontier K := tips _ (Or.inr (Or.inr (Or.inl rfl)))
  have rb₀ : (D.toFun u b₀).1 ∈ frontier K := tips _ (Or.inr (Or.inr (Or.inr rfl)))
  have arc₁ : D.IsArcIn K o a₁ b₁ := ⟨up, lt_period up inj₁, ra₁, rb₁, mid₁, inj₁⟩
  have arc₀ : D.IsArcIn K u a₀ b₀ := ⟨lo, lt_period lo inj₀, ra₀, rb₀, mid₀, inj₀⟩
  obtain ⟨fwd₁, fwd₀, -⟩ := legs 1 (by simp)
  obtain ⟨bwd₁, bwd₀, -⟩ := legs (-1) (by simp)
  -- the legs on the over arc
  have f₁ : f 1 = (D.toFun o b₁).1 := by
    refine legExit_fwd fwd₁ hs.2 rb₁.2 ?_
    rintro r ⟨r₁, r₂⟩
    exact mid₁ r ⟨hs.1.trans r₁, r₂⟩
  have f₂ : f (-1) = (D.toFun o a₁).1 := by
    refine legExit_bwd bwd₁ hs.1 ra₁.2 ?_
    rintro r ⟨r₁, r₂⟩
    exact mid₁ r ⟨r₁, r₂.trans hs.2⟩
  -- the legs on the under arc, whose direction depends on a sign
  have ends : (g 1 = (D.toFun u b₀).1 ∧ g (-1) = (D.toFun u a₀).1) ∨
      (g 1 = (D.toFun u a₀).1 ∧ g (-1) = (D.toFun u b₀).1) := by
    have transversal : D.crossingSign o s u t ≠ 0 := by
      intro flat
      rw [crossingSign] at flat
      refine D.transverse o u s t (cr.1.trans cr.2.1.symm) ?_ (sign_eq_zero_iff.1 flat)
      exact fun h => cr.2.2.ne' (congrArg Prod.snd h)
    have pm : (if pos then (1 : SignType) else -1) ≠ 0 := by
      split_ifs <;> decide
    have units : ∀ e : SignType, e ≠ 0 → e = 1 ∨ e = -1 := by decide
    have ahead : ∀ w, D.LegExit K u t 1 w → w = (D.toFun u b₀).1 := by
      intro w leg
      refine legExit_fwd leg ht.2 rb₀.2 ?_
      rintro r ⟨r₁, r₂⟩
      exact mid₀ r ⟨ht.1.trans r₁, r₂⟩
    have behind : ∀ w, D.LegExit K u t (-1) w → w = (D.toFun u a₀).1 := by
      intro w leg
      refine legExit_bwd leg ht.1 ra₀.2 ?_
      rintro r ⟨r₁, r₂⟩
      exact mid₀ r ⟨r₁, r₂.trans ht.2⟩
    obtain ⟨e, plus, minus, e0⟩ : ∃ e : SignType, D.LegExit K u t (e * 1) (g 1) ∧
        D.LegExit K u t (e * -1) (g (-1)) ∧ e ≠ 0 :=
      ⟨_, fwd₀, bwd₀, mul_ne_zero pm transversal⟩
    rcases units e e0 with rfl | rfl
    · rw [one_mul] at plus minus
      exact Or.inl ⟨ahead _ plus, behind _ minus⟩
    · rw [mul_one] at plus
      rw [neg_mul_neg, one_mul] at minus
      exact Or.inr ⟨behind _ plus, ahead _ minus⟩
  -- a common point of the arcs is the crossing, and that is an interior point
  have sep : ∀ w ∈ frontier K, ∀ v ∈ Icc a₁ b₁, ∀ r ∈ Icc a₀ b₀,
      (D.toFun o v).1 = w → (D.toFun u r).1 = w → False := by
    intro w wRim v hv r hr ev er
    have hw : w ∈ ({c} : Set (ℝ × ℝ)) := by
      rw [← meet]
      exact ⟨⟨v, hv, ev⟩, ⟨r, hr, er⟩⟩
    rw [mem_singleton_iff] at hw
    rw [hw] at wRim
    exact wRim.2 deep
  have layers : D.HasLayersIn K (m := 2) ![u, o] ![a₀, a₁] ![b₀, b₁] := by
    refine ⟨Fin.forall_fin_two.2 ⟨arc₀, arc₁⟩, ?_, ?_⟩
    · ext w
      rw [pic, mem_union, mem_iUnion, Fin.exists_fin_two]
      exact or_comm
    · intro w hw
      rw [sole, mem_singleton_iff] at hw
      refine ⟨1, 0, Fin.zero_lt_one, s, ⟨hs.1.le, hs.2.le⟩, t,
        ⟨ht.1.le, ht.2.le⟩, ?_⟩
      rw [hw]
      exact cr
  refine ⟨o, s, u, t, cr, f, g, η, legs, disj, inside,
    a₁, b₁, a₀, b₀, hs, ht, layers, ?_, ?_, ?_, ?_⟩
  · rcases ends with ⟨g₁, g₂⟩ | ⟨g₁, g₂⟩
    all_goals
      rw [rim, f₁, f₂, g₁, g₂]
      ext w
      simp only [mem_insert_iff, mem_singleton_iff]
      tauto
  · intro same
    rw [f₁] at same
    rcases ends with ⟨g₁, -⟩ | ⟨g₁, -⟩
    · exact sep _ rb₁ b₁ ⟨up.le, le_rfl⟩ b₀ ⟨lo.le, le_rfl⟩ rfl
        (g₁.symm.trans same.symm)
    · exact sep _ rb₁ b₁ ⟨up.le, le_rfl⟩ a₀ ⟨le_rfl, lo.le⟩ rfl
        (g₁.symm.trans same.symm)
  · intro same
    rw [f₂] at same
    rcases ends with ⟨-, g₂⟩ | ⟨-, g₂⟩
    · exact sep _ ra₁ a₁ ⟨le_rfl, up.le⟩ a₀ ⟨le_rfl, lo.le⟩ rfl
        (g₂.symm.trans same.symm)
    · exact sep _ ra₁ a₁ ⟨le_rfl, up.le⟩ b₀ ⟨lo.le, le_rfl⟩ rfl
        (g₂.symm.trans same.symm)
  · refine Fin.forall_fin_two.2
      ⟨Fin.forall_fin_two.2 ⟨fun ne => (ne rfl).elim, ?_⟩,
        Fin.forall_fin_two.2 ⟨?_, fun ne => (ne rfl).elim⟩⟩
    · rintro - w wRim ⟨r, hr, er⟩ ⟨v, hv, ev⟩
      exact sep w wRim v hv r hr ev er
    · rintro - w wRim ⟨v, hv, ev⟩ ⟨r, hr, er⟩
      exact sep w wRim v hv r hr ev er

/-- Wherever the diagram with the crossing touches the rim of the disc, it leaves the disc. -/
theorem rimExits_of_smoothing {S : Set (ℝ × ℝ)} {c : ℝ × ℝ}
    {pos : Bool} (smoothing : D.IsSmoothingAt c pos K S) :
    RimExits D K := by
  obtain ⟨o, s, u, t, -, f, g, η, -, -, -, a₁, b₁, a₀, b₀, -, -, layers, -, -, -, sep⟩ :=
    arcs_of_smoothing smoothing
  obtain ⟨disc, deep, sole, -⟩ := smoothing
  refine rimExits_of_arcs (isClosed_of_disc disc) ?_ layers.1 layers.2.1 sep
  intro w hw
  rw [sole, mem_singleton_iff] at hw
  rw [hw]
  exact deep

/-! ### Simple arcs and the curves in them -/

/-- The time at which a simple arc passes through a point depends continuously on the point. -/
lemma exists_param {y z : ℝ × ℝ}
    (η : Path y z) (inj : Injective η) :
    ∃ τ : ℝ × ℝ → ℝ,
      ContinuousOn τ (range η) ∧
      (∀ w ∈ range η,
        τ w ∈ Icc (0 : ℝ) 1 ∧ η.extend (τ w) = w) ∧
      τ y = 0 ∧ τ z = 1 := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ × ℝ → unitInterval, LeftInverse g η :=
    ⟨invFun η, leftInverse_invFun inj⟩
  have emb := (η.continuous.isClosedEmbedding inj).isEmbedding
  have val : Continuous (fun v : unitInterval => (v : ℝ)) := continuous_subtype_val
  refine ⟨fun w => (g w : ℝ), ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨r, rfl⟩
    have lim : Filter.Tendsto (fun w => (g w : ℝ)) (Filter.map η (𝓝 r))
        (𝓝 (g (η r) : ℝ)) := by
      rw [Filter.tendsto_map'_iff, hg r]
      exact (val.tendsto r).congr fun v => (congrArg Subtype.val (hg v)).symm
    rw [emb.map_nhds_eq] at lim
    exact lim
  · rintro _ ⟨r, rfl⟩
    have time : (g (η r) : ℝ) = r := congrArg Subtype.val (hg r)
    refine ⟨(g (η r)).2, ?_⟩
    exact (congrArg η.extend time).trans (η.extend_apply r.2)
  · simpa using congrArg Subtype.val (hg 0)
  · simpa using congrArg Subtype.val (hg 1)

/-- A continuous injective real function maps an interval centred at `x` to a neighbourhood of its
value at `x`. -/
lemma image_mem_nhds {f : ℝ → ℝ} {x r : ℝ} (r0 : 0 < r)
    (cf : ContinuousOn f (Icc (x - r) (x + r)))
    (inj : InjOn f (Icc (x - r) (x + r))) :
    f '' Icc (x - r) (x + r) ∈ 𝓝 (f x) := by
  have left : x - r < x := by linarith
  have right : x < x + r := by linarith
  have whole : x - r ≤ x + r := by linarith
  have centre : x ∈ Icc (x - r) (x + r) := ⟨left.le, right.le⟩
  have first : x - r ∈ Icc (x - r) (x + r) := left_mem_Icc.2 whole
  have last : x + r ∈ Icc (x - r) (x + r) := right_mem_Icc.2 whole
  obtain incr | decr := cf.strictMonoOn_of_injOn_Icc' whole inj
  · refine Filter.mem_of_superset ?_ (intermediate_value_Icc whole cf)
    exact Icc_mem_nhds (incr first centre left) (incr centre last right)
  · refine Filter.mem_of_superset ?_ (intermediate_value_Icc' whole cf)
    exact Icc_mem_nhds (decr centre last right) (decr first centre left)

/-- An open set in which the picture is part of one simple arc contains no double point. -/
lemma not_crossing_of_arc {y z : ℝ × ℝ} (η : Path y z)
    (simple : Injective η) {V : Set (ℝ × ℝ)} (oV : IsOpen V)
    (within : D.image ∩ V ⊆ range η)
    {k l : Fin D.n} {u v : ℝ} (uV : (D.toFun k u).1 ∈ V)
    (same : (D.toFun l v).1 = (D.toFun k u).1) :
    D.toFun k u = D.toFun l v := by
  obtain ⟨τ, cτ, hτ, -⟩ := exists_param η simple
  have reach : ∀ (i : Fin D.n) (x : ℝ),
      (D.toFun i x).1 ∈ V → (D.toFun i x).1 ∈ range η := by
    intro i x xV
    exact within ⟨mem_iUnion.2 ⟨i, x, rfl⟩, xV⟩
  have back : ∀ (i : Fin D.n) (x : ℝ), (D.toFun i x).1 ∈ V →
      η.extend (τ (D.toFun i x).1) = (D.toFun i x).1 := by
    intro i x xV
    exact (hτ _ (reach i x xV)).2
  -- a branch runs through a whole interval of the arc, even with its height restricted
  have sweep : ∀ (i : Fin D.n) (r : ℝ) (O : Set ℝ), IsOpen O →
      (D.toFun i r).2 ∈ O → (D.toFun i r).1 ∈ V →
      {m | ∃ x, (D.toFun i x).1 ∈ V ∧ (D.toFun i x).2 ∈ O ∧
        τ (D.toFun i x).1 = m} ∈ 𝓝 (τ (D.toFun i r).1) := by
    intro i r O oO rO rV
    obtain ⟨d, d0, inj⟩ := _root_.Khovanov.a5s.proj_injOn_near D i r
    have opn : IsOpen {x | (D.toFun i x).1 ∈ V ∧ (D.toFun i x).2 ∈ O} :=
      (oV.preimage (cont D i)).inter (oO.preimage (D.smooth i).continuous.snd)
    obtain ⟨ε, ε0, ball⟩ := Metric.isOpen_iff.1 opn r ⟨rV, rO⟩
    obtain ⟨δ, δ0, small⟩ := exists_between (lt_min d0 ε0)
    have δd : δ < d := small.trans_le (min_le_left _ _)
    have δε : δ < ε := small.trans_le (min_le_right _ _)
    have good : ∀ x ∈ Icc (r - δ) (r + δ),
        (D.toFun i x).1 ∈ V ∧ (D.toFun i x).2 ∈ O := by
      rintro x ⟨x₁, x₂⟩
      have near : x ∈ Metric.ball r ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith
      exact ball near
    have c₁ : ContinuousOn (fun x => τ (D.toFun i x).1) (Icc (r - δ) (r + δ)) :=
      cτ.comp (cont D i).continuousOn fun x hx => reach i x (good x hx).1
    have i₁ : InjOn (fun x => τ (D.toFun i x).1) (Icc (r - δ) (r + δ)) := by
      intro x hx x' hx' e
      have e' : τ (D.toFun i x).1 = τ (D.toFun i x').1 := e
      have point : (D.toFun i x).1 = (D.toFun i x').1 :=
        calc (D.toFun i x).1 = η.extend (τ (D.toFun i x).1) :=
              (back i x (good x hx).1).symm
          _ = η.extend (τ (D.toFun i x').1) := by rw [e']
          _ = (D.toFun i x').1 := back i x' (good x' hx').1
      have wide : x ∈ Icc (r - d) (r + d) :=
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have wide' : x' ∈ Icc (r - d) (r + d) :=
        ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
      exact inj wide wide' point
    refine Filter.mem_of_superset (image_mem_nhds δ0 c₁ i₁) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, (good x hx).1, (good x hx).2, rfl⟩
  by_contra differ
  have heights : (D.toFun k u).2 ≠ (D.toFun l v).2 :=
    fun h => differ (Prod.ext same.symm h)
  obtain ⟨O, O', oO, oO', uO, vO, disj⟩ := t2_separation heights
  have n₁ := sweep k u O oO uO uV
  have n₂ := sweep l v O' oO' vO (by rw [same]; exact uV)
  rw [same] at n₂
  -- every time common to both branches belongs to a double point
  have many := infinite_of_mem_nhds _ (Filter.inter_mem n₁ n₂)
  refine many ((D.finite.image τ).subset ?_)
  rintro m ⟨⟨x, xV, xO, rfl⟩, x', xV', xO', e⟩
  refine ⟨(D.toFun k x).1, ⟨k, l, x, x', rfl, ?_, ?_⟩, rfl⟩
  · calc (D.toFun l x').1 = η.extend (τ (D.toFun l x').1) := (back l x' xV').symm
      _ = η.extend (τ (D.toFun k x).1) := by rw [e]
      _ = (D.toFun k x).1 := back k x xV
  · intro h
    refine Set.disjoint_left.1 disj xO ?_
    rw [h]
    exact xO'

/-- If a component is injective on every stretch shorter than a period, then no simple arc contains
all of it. -/
lemma no_loop {y z : ℝ × ℝ} (η : Path y z)
    (simple : Injective η) (i : Fin D.n)
    (lies : ∀ x, (D.toFun i x).1 ∈ range η)
    (inj : ∀ a b : ℝ, b < a + 1 →
      InjOn (fun x => (D.toFun i x).1) (Icc a b)) :
    False := by
  obtain ⟨τ, cτ, hτ, -⟩ := exists_param η simple
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, ∀ x, f x = τ (D.toFun i x).1 :=
    ⟨fun x => τ (D.toFun i x).1, fun _ => rfl⟩
  have cf : Continuous f :=
    (cτ.comp_continuous (cont D i) lies).congr fun x => (hf x).symm
  have mono : ∀ a b : ℝ, a ≤ b → b < a + 1 →
      StrictMonoOn f (Icc a b) ∨ StrictAntiOn f (Icc a b) := by
    intro a b ab short
    refine cf.continuousOn.strictMonoOn_of_injOn_Icc' ab ?_
    intro x hx x' hx' e
    rw [hf, hf] at e
    have point : (D.toFun i x).1 = (D.toFun i x').1 :=
      calc (D.toFun i x).1 = η.extend (τ (D.toFun i x).1) := (hτ _ (lies x)).2.symm
        _ = η.extend (τ (D.toFun i x').1) := by rw [e]
        _ = (D.toFun i x').1 := (hτ _ (lies x')).2
    exact inj a b short hx hx' point
  have loop : f 1 = f 0 := by
    have turn : D.toFun i (0 + 1) = D.toFun i 0 := D.periodic i 0
    rw [zero_add] at turn
    rw [hf, hf, turn]
  -- two overlapping stretches make up a period, and `f` has the same sense on both
  have s₀ : (0 : ℝ) < 1 / 3 := by norm_num
  have s₁ : (1 / 3 : ℝ) < 2 / 3 := by norm_num
  have s₂ : (2 / 3 : ℝ) < 1 := by norm_num
  have m₀ : (0 : ℝ) ∈ Icc (0 : ℝ) (2 / 3) := ⟨le_rfl, (s₀.trans s₁).le⟩
  have m₁ : (1 / 3 : ℝ) ∈ Icc (0 : ℝ) (2 / 3) := ⟨s₀.le, s₁.le⟩
  have m₂ : (2 / 3 : ℝ) ∈ Icc (0 : ℝ) (2 / 3) := ⟨(s₀.trans s₁).le, le_rfl⟩
  have n₁ : (1 / 3 : ℝ) ∈ Icc (1 / 3 : ℝ) 1 := ⟨le_rfl, (s₁.trans s₂).le⟩
  have n₂ : (2 / 3 : ℝ) ∈ Icc (1 / 3 : ℝ) 1 := ⟨s₁.le, s₂.le⟩
  have n₃ : (1 : ℝ) ∈ Icc (1 / 3 : ℝ) 1 := ⟨(s₁.trans s₂).le, le_rfl⟩
  rcases mono 0 (2 / 3) (by norm_num) (by norm_num) with up | down <;>
    rcases mono (1 / 3) 1 (by norm_num) (by norm_num) with up' | down'
  · linarith [up m₀ m₁ s₀, up' n₁ n₃ (s₁.trans s₂)]
  · exact lt_asymm (up m₁ m₂ s₁) (down' n₁ n₂ s₁)
  · exact lt_asymm (down m₁ m₂ s₁) (up' n₁ n₂ s₁)
  · linarith [down m₀ m₁ s₀, down' n₁ n₃ (s₁.trans s₂)]

/-- A connected set covered by two disjoint closed sets lies in the first of them as soon as it has
a point there. -/
lemma subset_of_two_closed {T A B : Set (ℝ × ℝ)}
    (conn : IsPreconnected T) (cA : IsClosed A) (cB : IsClosed B)
    (disj : Disjoint A B) (cover : T ⊆ A ∪ B)
    {x : ℝ × ℝ} (xT : x ∈ T) (xA : x ∈ A) : T ⊆ A := by
  intro v vT
  rcases cover vT with vA | vB
  · exact vA
  · obtain ⟨m, -, mA, mB⟩ := isPreconnected_closed_iff.1 conn A B cA cB cover
      ⟨x, xT, xA⟩ ⟨v, vT, vB⟩
    exact absurd mB (Set.disjoint_left.1 disj mA)

/-! ### The diagram without the crossing -/

/-- If two diagrams agree outside the open cylinder over `K`, then their pictures agree outside the
interior of `K`. -/
lemma image_off {E : PlaneDiagram}
    (agree : D.orientedOutside K = E.orientedOutside K)
    {z : ℝ × ℝ} (off : z ∉ interior K)
    (pic : z ∈ D.image) : z ∈ E.image := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 pic
  obtain ⟨x, rfl⟩ := hi
  obtain ⟨i', x', lift, -⟩ := PlaneDiagram.a5s.exists_of_oriented agree off
  refine mem_iUnion.2 ⟨i', x', ?_⟩
  exact congrArg Prod.fst lift

variable {P Q : PlaneDiagram} {W : Set (ℝ × ℝ)}
variable {o : ℝ × ℝ} {β : Bool}

/-- The smoothed diagram has no double point in the disc. -/
theorem zero_no_crossing (sm : P.IsSmoothingAt o β W Q.image)
    (agree : Q.orientedOutside W = P.orientedOutside W) :
    Q.crossings ∩ W = ∅ := by
  obtain ⟨-, centre, only, -, -, _, _, _, _, -, _, _, η, legs, apart, pic, -⟩ := sm
  rw [eq_empty_iff_forall_notMem]
  rintro w ⟨cross, wW⟩
  -- on the rim the crossed diagram would have the same double point, but it has only the centre
  have inner : w ∈ interior W := by
    by_contra out
    have old : w ∈ P.crossings ∩ W :=
      ⟨PlaneDiagram.a5s.mem_crossings_of_off agree out cross, wW⟩
    rw [only] at old
    have central : w = o := old
    refine out ?_
    rw [central]
    exact centre
  obtain ⟨k, l, u, v, rfl, same, differ⟩ := cross
  -- an arc that is alone near the double point cannot contain it
  have exclude : ∀ (s : SignType) (R : Set (ℝ × ℝ)),
      Injective (η s) → IsClosed R → Disjoint (range (η s)) R →
      Q.image ∩ W ⊆ range (η s) ∪ R →
      (Q.toFun k u).1 ∉ range (η s) := by
    intro s R simple cR disj cover hit
    have oV : IsOpen (interior W \ R) := isOpen_interior.sdiff cR
    refine differ (not_crossing_of_arc (η s) simple oV ?_
      ⟨inner, Set.disjoint_left.1 disj hit⟩ same)
    rintro m ⟨mQ, mW, mR⟩
    have either : m ∈ range (η s) ∪ R := cover ⟨mQ, interior_subset mW⟩
    exact either.resolve_right mR
  have closed : ∀ s, IsClosed (range (η s)) :=
    fun s => (isCompact_range (η s).continuous).isClosed
  have somewhere : (Q.toFun k u).1 ∈ range (η 1) ∪ range (η (-1)) :=
    pic.subset ⟨mem_iUnion.2 ⟨k, u, rfl⟩, wW⟩
  rcases somewhere with hit | hit
  · exact exclude 1 _ (legs 1 (by simp)).2.2 (closed (-1)) apart pic.subset hit
  · exact exclude (-1) _ (legs (-1) (by simp)).2.2 (closed 1) apart.symm
      (pic.trans (union_comm _ _)).subset hit

/-- The smoothed diagram runs through each arc of the smoothing during a single interval of
time. -/
lemma exists_arc (cW : IsClosed W) (clean : P.crossings ∩ W = ∅)
    {y z : ℝ × ℝ} (η : Path y z) (simple : Injective η)
    {S : Set (ℝ × ℝ)} (cS : IsClosed S) (apart : Disjoint (range η) S)
    (pic : P.image ∩ W = range η ∪ S)
    (rim : range η ∩ frontier W ⊆ {y, z}) :
    ∃ i p q, P.IsArcIn W i p q ∧
      (fun x => (P.toFun i x).1) '' Icc p q = range η ∧
      (((P.toFun i p).1 = y ∧ (P.toFun i q).1 = z) ∨
        ((P.toFun i q).1 = y ∧ (P.toFun i p).1 = z)) := by
  -- the midpoint of the arc is an inner point of the disc
  have h₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have h₁ : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨r, r0, r1⟩ : ∃ r : unitInterval, (0 : ℝ) < r ∧ (r : ℝ) < 1 :=
    ⟨⟨1 / 2, h₀.le, h₁.le⟩, h₀, h₁⟩
  have mid : η r ∈ P.image ∩ W := by
    rw [pic]
    exact Or.inl ⟨r, rfl⟩
  have inner : η r ∈ interior W := by
    by_contra out
    have edge : η r ∈ frontier W := ⟨subset_closure mid.2, out⟩
    rcases rim ⟨⟨r, rfl⟩, edge⟩ with e | e
    · have same : r = 0 := simple (e.trans η.source.symm)
      exact r0.ne' (by simp [same])
    · have e' : η r = z := e
      have same : r = 1 := simple (e'.trans η.target.symm)
      exact r1.ne (by simp [same])
  obtain ⟨i, x₀, hx₀⟩ := mem_iUnion.1 mid.1
  let f : ℝ → ℝ × ℝ := fun x => (P.toFun i x).1
  have cf : Continuous f := cont P i
  have start : f x₀ = η r := hx₀
  have startIn : f x₀ ∈ interior W := by
    rw [start]
    exact inner
  have turn : ∀ (x : ℝ) (n : ℤ), f (x + n) = f x := by
    intro x n
    change (P.toFun i (x + n)).1 = (P.toFun i x).1
    rw [toFun_add_int]
  -- as there are no double points, less than a period spent in the disc is embedded
  have embed : ∀ l u : ℝ, u < l + 1 →
      MapsTo f (Icc l u) W → InjOn f (Icc l u) := by
    intro l u less stays x hx x' hx' e
    have off : (P.toFun i x).1 ∉ P.crossings := by
      intro cr
      have bad : (P.toFun i x).1 ∈ P.crossings ∩ W := ⟨cr, stays hx⟩
      rw [clean] at bad
      exact bad
    have point : (P.toFun i x).1 = (P.toFun i x').1 := e
    have lifted : P.toFun i x = P.toFun i x' := by
      by_contra differ
      exact off ⟨i, i, x, x', rfl, point.symm, differ⟩
    obtain ⟨-, n, hn⟩ := P.eq _ _ _ _ lifted
    have n₁ : (n : ℝ) < 1 := by linarith [hx.1, hx.2, hx'.1, hx'.2]
    have n₂ : (-1 : ℝ) < n := by linarith [hx.1, hx.2, hx'.1, hx'.2]
    have n₀ : n = 0 := by
      have both : -1 < n ∧ n < 1 :=
        ⟨by exact_mod_cast n₂, by exact_mod_cast n₁⟩
      omega
    rw [n₀, Int.cast_zero] at hn
    linarith
  -- by connectedness the component cannot change arcs within the disc
  have along : ∀ T : Set ℝ, IsPreconnected T → x₀ ∈ T →
      MapsTo f T W → MapsTo f T (range η) := by
    intro T conn has stays
    have cover : f '' T ⊆ range η ∪ S := by
      rintro _ ⟨x, hx, rfl⟩
      exact pic.subset ⟨mem_iUnion.2 ⟨i, x, rfl⟩, stays hx⟩
    have inside := subset_of_two_closed (conn.image f cf.continuousOn)
      (isCompact_range η.continuous).isClosed cS apart cover
      (mem_image_of_mem f has) ⟨r, start.symm⟩
    exact fun x hx => inside (mem_image_of_mem f hx)
  have leaves : ∃ x, f x ∉ W := by
    by_contra! all
    refine no_loop η simple i ?_ ?_
    · intro x
      exact along univ isPreconnected_univ (mem_univ _) (fun x' _ => all x') (mem_univ x)
    · intro l u less
      exact embed l u less fun x _ => all x
  obtain ⟨x₁, out₁⟩ := leaves
  have out₂ : f x₁ ∉ interior W := fun h => out₁ (interior_subset h)
  -- the exits nearest to the starting time, on both sides of it
  let Z : Set ℝ := (f ⁻¹' interior W)ᶜ
  have cZ : IsClosed Z := (isOpen_interior.preimage cf).isClosed_compl
  obtain ⟨q, ⟨after, outq⟩, least⟩ : ∃ q, IsLeast (Ici x₀ ∩ Z) q := by
    have bdd : BddBelow (Ici x₀ ∩ Z) := ⟨x₀, fun _ h => h.1⟩
    refine ⟨sInf (Ici x₀ ∩ Z), (isClosed_Ici.inter cZ).csInf_mem ?_ bdd,
      fun _ h => csInf_le bdd h⟩
    refine ⟨x₁ + ⌈x₀ - x₁⌉, mem_Ici.2 ?_, ?_⟩
    · linarith [Int.le_ceil (x₀ - x₁)]
    · change f (x₁ + ⌈x₀ - x₁⌉) ∉ interior W
      rw [turn]
      exact out₂
  obtain ⟨p, ⟨before, outp⟩, greatest⟩ : ∃ p, IsGreatest (Iic x₀ ∩ Z) p := by
    have bdd : BddAbove (Iic x₀ ∩ Z) := ⟨x₀, fun _ h => h.1⟩
    refine ⟨sSup (Iic x₀ ∩ Z), (isClosed_Iic.inter cZ).csSup_mem ?_ bdd,
      fun _ h => le_csSup bdd h⟩
    refine ⟨x₁ + ⌊x₀ - x₁⌋, mem_Iic.2 ?_, ?_⟩
    · linarith [Int.floor_le (x₀ - x₁)]
    · change f (x₁ + ⌊x₀ - x₁⌋) ∉ interior W
      rw [turn]
      exact out₂
  have right : x₀ < q := by
    refine lt_of_le_of_ne after ?_
    rintro rfl
    exact outq startIn
  have left : p < x₀ := by
    refine lt_of_le_of_ne before ?_
    rintro rfl
    exact outp startIn
  have ivl : ExitIvl P W i p q := by
    refine ⟨left.trans right, outp, outq, ?_⟩
    rintro x ⟨px, xq⟩
    by_contra out
    obtain early | late := le_total x x₀
    · have xp : x ≤ p := greatest ⟨early, out⟩
      linarith
    · have qx : q ≤ x := least ⟨late, out⟩
      linarith
  have within : MapsTo f (Icc p q) W := fun _ hx => ivl.mem_K cW hx
  have onArc : MapsTo f (Icc p q) (range η) :=
    along _ isPreconnected_Icc ⟨left.le, right.le⟩ within
  -- a full period in the disc would include the time `x₁`, up to an integer
  have short : q < p + 1 := by
    by_contra! long
    refine out₁ ?_
    have parts : p + Int.fract (x₁ - p) + ⌊x₁ - p⌋ = x₁ := by
      linarith [Int.fract_add_floor (x₁ - p)]
    have back := turn (p + Int.fract (x₁ - p)) ⌊x₁ - p⌋
    rw [parts] at back
    have spot : p + Int.fract (x₁ - p) ∈ Icc p q :=
      ⟨by linarith [Int.fract_nonneg (x₁ - p)], by linarith [Int.fract_lt_one (x₁ - p)]⟩
    rw [back]
    exact within spot
  have inj : InjOn f (Icc p q) := embed p q short within
  have pI : p ∈ Icc p q := left_mem_Icc.2 ivl.1.le
  have qI : q ∈ Icc p q := right_mem_Icc.2 ivl.1.le
  have edgep : f p ∈ frontier W := ⟨subset_closure (within pI), outp⟩
  have edgeq : f q ∈ frontier W := ⟨subset_closure (within qI), outq⟩
  have ends : (f p = y ∧ f q = z) ∨ (f q = y ∧ f p = z) := by
    have differ : f p ≠ f q := fun e => ivl.1.ne (inj pI qI e)
    have endp : f p = y ∨ f p = z := rim ⟨onArc pI, edgep⟩
    have endq : f q = y ∨ f q = z := rim ⟨onArc qI, edgeq⟩
    rcases endp with e | e
    · exact Or.inl ⟨e, endq.resolve_left fun e' => differ (e.trans e'.symm)⟩
    · exact Or.inr ⟨endq.resolve_right fun e' => differ (e.trans e'.symm), e⟩
  -- the parameters reached form a connected set with `0` and `1` in it
  have covers : range η ⊆ f '' Icc p q := by
    obtain ⟨τ, cτ, hτ, τy, τz⟩ := exists_param η simple
    have cτf : ContinuousOn (fun x => τ (f x)) (Icc p q) :=
      cτ.comp cf.continuousOn onArc
    have conn : IsPreconnected ((fun x => τ (f x)) '' Icc p q) :=
      isPreconnected_Icc.image _ cτf
    have zero : (0 : ℝ) ∈ (fun x => τ (f x)) '' Icc p q := by
      rcases ends with ⟨e, -⟩ | ⟨e, -⟩
      · exact ⟨p, pI, (congrArg τ e).trans τy⟩
      · exact ⟨q, qI, (congrArg τ e).trans τy⟩
    have one : (1 : ℝ) ∈ (fun x => τ (f x)) '' Icc p q := by
      rcases ends with ⟨-, e⟩ | ⟨-, e⟩
      · exact ⟨q, qI, (congrArg τ e).trans τz⟩
      · exact ⟨p, pI, (congrArg τ e).trans τz⟩
    intro w hw
    obtain ⟨x, hx, e⟩ := conn.Icc_subset zero one (hτ w hw).1
    have e' : τ (f x) = τ w := e
    refine ⟨x, hx, ?_⟩
    calc f x = η.extend (τ (f x)) := (hτ _ (onArc hx)).2.symm
      _ = η.extend (τ w) := by rw [e']
      _ = w := (hτ w hw).2
  refine ⟨i, p, q, ⟨ivl.1, short, edgep, edgeq, ivl.2.2.2, inj⟩, ?_, ends⟩
  exact Subset.antisymm onArc.image_subset covers

/-- The part of the smoothed diagram in the disc is a pair of disjoint arcs, and these end where
the legs of the crossing meet the rim. -/
theorem zero_arcs (sm : P.IsSmoothingAt o β W Q.image)
    (agree : Q.orientedOutside W = P.orientedOutside W) :
    ∃ k u l v, P.IsCrossing o k u l v ∧
      ∃ (f g : SignType → ℝ × ℝ),
        (∀ s ∈ ({1, -1} : Set SignType),
          P.LegExit W k u s (f s) ∧
            P.LegExit W l v
              ((if β then 1 else -1) * P.crossingSign k u l v * s) (g s)) ∧
        ∃ χ a b, Q.HasLayersIn W (m := 2) χ a b ∧
          Disjoint ((fun r => (Q.toFun (χ 0) r).1) '' Icc (a 0) (b 0))
            ((fun r => (Q.toFun (χ 1) r).1) '' Icc (a 1) (b 1)) ∧
          ∀ n : Fin 2,
            ((Q.toFun (χ n) (a n)).1 = f (![1, -1] n) ∧
              (Q.toFun (χ n) (b n)).1 = g (![1, -1] n)) ∨
            ((Q.toFun (χ n) (b n)).1 = f (![1, -1] n) ∧
              (Q.toFun (χ n) (a n)).1 = g (![1, -1] n)) := by
  have cW := isClosed_of_disc sm.1
  have clean := zero_no_crossing sm agree
  obtain ⟨k, u, l, v, cross, f, g, η, legs, apart, pic,
    -, -, -, -, -, -, -, corners, -, -, -⟩ := arcs_of_smoothing sm
  have closed : ∀ s, IsClosed (range (η s)) :=
    fun s => (isCompact_range (η s).continuous).isClosed
  have tips : ∀ s, f s ∈ range (η s) ∧ g s ∈ range (η s) := by
    intro s
    exact ⟨⟨0, (η s).source⟩, ⟨1, (η s).target⟩⟩
  have four : ∀ w ∈ range (η 1) ∪ range (η (-1)), w ∈ frontier W →
      w = f 1 ∨ w = g 1 ∨ w = f (-1) ∨ w = g (-1) := by
    intro w hit edge
    have new : w ∈ Q.image ∩ W := pic.symm.subset hit
    have old : w ∈ P.image ∩ frontier W :=
      ⟨image_off agree edge.2 new.1, edge⟩
    simpa [corners] using old
  -- of the four rim points, an arc contains just its own two ends
  have rim₁ : range (η 1) ∩ frontier W ⊆ {f 1, g 1} := by
    rintro w ⟨hit, edge⟩
    have off : w ∉ range (η (-1)) := Set.disjoint_left.1 apart hit
    obtain e | e | e | e := four w (Or.inl hit) edge
    · exact Or.inl e
    · exact Or.inr e
    · rw [e] at off
      exact absurd (tips (-1)).1 off
    · rw [e] at off
      exact absurd (tips (-1)).2 off
  have rim₂ : range (η (-1)) ∩ frontier W ⊆ {f (-1), g (-1)} := by
    rintro w ⟨hit, edge⟩
    have off : w ∉ range (η 1) := Set.disjoint_left.1 apart.symm hit
    obtain e | e | e | e := four w (Or.inr hit) edge
    · rw [e] at off
      exact absurd (tips 1).1 off
    · rw [e] at off
      exact absurd (tips 1).2 off
    · exact Or.inl e
    · exact Or.inr e
  obtain ⟨i₁, a₁, b₁, arc₁, trace₁, join₁⟩ :=
    exists_arc cW clean (η 1) (legs 1 (by simp)).2.2 (closed (-1)) apart pic rim₁
  obtain ⟨i₂, a₂, b₂, arc₂, trace₂, join₂⟩ :=
    exists_arc cW clean (η (-1)) (legs (-1) (by simp)).2.2 (closed 1) apart.symm
      (pic.trans (union_comm _ _)) rim₂
  have layers : Q.HasLayersIn W (m := 2) ![i₁, i₂] ![a₁, a₂] ![b₁, b₂] := by
    refine ⟨Fin.forall_fin_two.2 ⟨arc₁, arc₂⟩, ?_, ?_⟩
    · rw [pic, ← trace₁, ← trace₂]
      ext w
      simp only [Fin.exists_fin_two, mem_iUnion, mem_union,
        Matrix.cons_val_one, Matrix.cons_val_zero]
    · simp [clean]
  refine ⟨k, u, l, v, cross, f, g, ?_,
    ![i₁, i₂], ![a₁, a₂], ![b₁, b₂], layers, ?_, ?_⟩
  · intro s hs
    exact ⟨(legs s hs).1, (legs s hs).2.1⟩
  · simpa [trace₁, trace₂] using apart
  · exact Fin.forall_fin_two.2 ⟨join₁, join₂⟩

/-- In the disc the smoothed diagram is free of crossings and layered by two arcs.  Each of them
connects an end of the upper branch with an end of the lower one. -/
theorem zero_layered (sm : P.IsSmoothingAt o β W Q.image)
    (agree : Q.orientedOutside W = P.orientedOutside W) :
    Q.crossings ∩ W = ∅ ∧
      ∃ k u l v, P.IsCrossing o k u l v ∧
        ∃ (f g : SignType → ℝ × ℝ),
          (∀ s ∈ ({1, -1} : Set SignType),
            P.LegExit W k u s (f s) ∧
              P.LegExit W l v
                ((if β then 1 else -1) * P.crossingSign k u l v * s) (g s)) ∧
          ∃ χ a b, Q.HasLayersIn W (m := 2) χ a b ∧
            ∀ n : Fin 2,
              ((Q.toFun (χ n) (a n)).1 = f (![1, -1] n) ∧
                (Q.toFun (χ n) (b n)).1 = g (![1, -1] n)) ∨
              ((Q.toFun (χ n) (b n)).1 = f (![1, -1] n) ∧
                (Q.toFun (χ n) (a n)).1 = g (![1, -1] n)) := by
  obtain ⟨k, u, l, v, cross, f, g, legs, χ, a, b, layers, -, join⟩ := zero_arcs sm agree
  exact ⟨zero_no_crossing sm agree,
    k, u, l, v, cross, f, g, legs, χ, a, b, layers, join⟩

/-- Wherever the smoothed diagram meets the rim, it leaves the disc. -/
theorem rimExits_zero (sm : D.IsSmoothingAt o β K Q.image)
    (agree : Q.orientedOutside K = D.orientedOutside K) :
    RimExits Q K := by
  have clean := zero_no_crossing sm agree
  obtain ⟨_, _, _, _, -, _, _, -, χ, a, b, layers, apart, -⟩ := zero_arcs sm agree
  refine rimExits_of_arcs (isClosed_of_disc sm.1) (by simp [clean])
    layers.1 layers.2.1 ?_
  intro n n' distinct w _ wn wn'
  fin_cases n
  · fin_cases n'
    · exact distinct rfl
    · exact apart.le_bot ⟨wn, wn'⟩
  · fin_cases n'
    · exact apart.le_bot ⟨wn', wn⟩
    · exact distinct rfl

end Khovanov.PlaneDiagram.sa

namespace Khovanov.PlaneDiagram.SkeinGeo

open sa

variable {P : PlaneDiagram} {o : ℝ × ℝ} {β : Bool}
variable {W X : Set (ℝ × ℝ)}
variable {A B Z : PlaneDiagram}

/-- The disc of a smoothing is layered by the two arcs through the crossing, the under arc
first. -/
theorem layered_of_smoothing (sm : P.IsSmoothingAt o β W X) :
    ∃ k u l v a b c d, P.IsCrossing o k u l v ∧
      u ∈ Ioo a b ∧ v ∈ Ioo c d ∧
      P.HasLayersIn W (m := 2) ![l, k] ![c, a] ![d, b] := by
  obtain ⟨k, u, l, v, cross, _, _, _, -, -, -, a, b, c, d, upper, lower, layers, -⟩ :=
    arcs_of_smoothing sm
  exact ⟨k, u, l, v, a, b, c, d, cross, upper, lower, layers⟩

/-- The positive diagram of a skein triple is layered in the disc. -/
theorem layered_of_skein_pos (skein : IsSkeinTriple W o A B Z) :
    ∃ k u l v a b c d, A.IsCrossing o k u l v ∧
      u ∈ Ioo a b ∧ v ∈ Ioo c d ∧
      A.HasLayersIn W (m := 2) ![l, k] ![c, a] ![d, b] :=
  layered_of_smoothing skein.2.2.2.2.1

/-- The negative diagram of a skein triple is layered in the disc. -/
theorem layered_of_skein_neg (skein : IsSkeinTriple W o A B Z) :
    ∃ k u l v a b c d, B.IsCrossing o k u l v ∧
      u ∈ Ioo a b ∧ v ∈ Ioo c d ∧
      B.HasLayersIn W (m := 2) ![l, k] ![c, a] ![d, b] :=
  layered_of_smoothing skein.2.2.2.2.2

end Khovanov.PlaneDiagram.SkeinGeo
