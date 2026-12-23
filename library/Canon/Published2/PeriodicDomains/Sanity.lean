/-
Tests for the groups of periodic domains.
-/
import Canon.FloerAnalysis.MultiDiagram.Sanity
import Canon.Lemmas.Checks.Sutured.WholeCircles
import Canon.Published2.PeriodicDomains

/-!
# Tests for the groups of periodic domains

* Links: a diagram is admissible exactly when zero is its only periodic domain without a negative
  coefficient; the boundary of a periodic domain is a sum of whole circles; for two families the
  multi-periodic domains are the periodic ones.
* Values: the group is trivial for the diagram of genus one of `S³` and infinite cyclic for that of
  `S² × S¹` with two bigons, where their difference generates it.
* Non-examples: the whole surface and a single bigon.
* Three families: on the torus triple every pair has the trivial group, and the triply periodic
  domains are the multiples of the difference of the two triangles.
-/

namespace Published2.PeriodicDomainsSanity

open Set Filter Manifold3 HeegaardFloer FloerAnalysis PeriodicDomains
open FloerAnalysis.GenusOneDiagrams FloerAnalysis.MultiDiagramSanity

/-! ### Links -/

/-- The circles of both families. -/
def circles (D : PointedDiagram) : Set D.Surface :=
  circleSet D.lower ∪ circleSet D.upper

/-- Whether a function is a periodic domain depends only on its values off the circles and at the
basepoints. -/
private theorem periodicDomain_congr {X : Type*} [TopologicalSpace X] {S A B b : Set X}
    {φ ψ : X → ℤ} (h : ∀ x ∈ S \ (A ∪ B), φ x = ψ x) (hb : ∀ x ∈ b, ψ x = 0)
    (hφ : IsPeriodicDomain S A B b φ) : IsPeriodicDomain S A B b ψ := by
  have h3 := hφ.2.2
  refine ⟨fun x hx y hy => ?_, hb, ?_⟩
  · rw [← h x hx, ← h y (connectedComponentIn_subset _ _ hy)]
    exact hφ.1 x hx y hy
  · intro p hp c hc q hq
    have hoff : ∀ j, q j ∈ S \ (A ∪ B) := by
      intro j
      have hj := hq j
      clear hq h3 hφ h hb
      unfold cornerSet sector at hj
      first
        | unfold IsCrossingChart at hc
        | cases hc
      rcases (by decide : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) j with
        rfl | rfl | rfl | rfl <;>
      simp [pow_succ, show (1 : ZMod 4).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl,
        show (3 : ZMod 4).val = 3 from rfl] at * <;>
      grind
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (h3 p hp c hc q hq)
    rw [h _ (hoff j)]

/-- Every function that satisfies the conditions on a periodic domain off the circles gives one
periodic domain, zero on the circles. -/
theorem indicator_mem (D : PointedDiagram) {P : D.Surface → ℤ}
    (hP : IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) (range D.w) P) :
    (circles D)ᶜ.indicator P ∈ periodicDomains D := by
  refine ⟨periodicDomain_congr (fun x hx => ?_) ?_ hP,
    fun p hp => indicator_of_notMem (notMem_compl_iff.2 hp) _⟩
  · exact (indicator_of_mem (s := (circles D)ᶜ) (fun h => hx.2 h) P).symm
  · rintro _ ⟨m, rfl⟩
    rw [indicator_of_mem (s := (circles D)ᶜ) (D.w_notMem m)]
    exact hP.2.1 _ ⟨m, rfl⟩

/-- Link. A diagram is admissible exactly when zero is its only periodic domain without a negative
coefficient. -/
theorem isAdmissible_iff (D : PointedDiagram) :
    D.IsAdmissible ↔ ∀ P ∈ periodicDomains D, 0 ≤ P → P = 0 := by
  constructor
  · intro h P hP h0
    funext p
    by_cases hp : p ∈ circleSet D.lower ∪ circleSet D.upper
    · exact hP.2 p hp
    · exact h P hP.1 (fun y _ => h0 y) p ⟨mem_univ p, hp⟩
  · intro h P hP h0 y hy
    have hyC : y ∈ (circles D)ᶜ := fun h => hy.2 h
    have := congrFun (h _ (indicator_mem D hP) fun x => indicator_nonneg
      (fun z hz => h0 z ⟨mem_univ z, hz⟩) x) y
    rwa [indicator_of_mem hyC] at this

/-- Link. The boundary of a periodic domain is a sum of whole circles: a function is one exactly
when it is constant on every region, zero at the basepoints and on the circles, and jumps across
every circle by one number, the coefficient of the circle in the boundary. -/
theorem mem_periodicDomains_iff (D : PointedDiagram) (P : D.Surface → ℤ) :
    P ∈ periodicDomains D ↔
      (∀ x ∉ circleSet D.lower ∪ circleSet D.upper,
        ∀ y ∈ connectedComponentIn (circleSet D.lower ∪ circleSet D.upper)ᶜ x, P y = P x) ∧
      (∀ m, P (D.w m) = 0) ∧ (∀ p ∈ circleSet D.lower ∪ circleSet D.upper, P p = 0) ∧
      ∃ m n : Fin D.d → ℤ, (∀ i, HasCircleJump P (circleSet D.upper) (D.lower i) (m i)) ∧
        ∀ j, HasCircleJump P (circleSet D.lower) (D.upper j) (n j) := by
  have h := Checks.WholeCircles.isPeriodicDomain_iff (b := range D.w) (φ := P)
    D.isCurveFamily_lower D.isCurveFamily_upper D.transverse
  rw [forall_mem_range] at h
  exact ⟨fun hP => have h' := h.1 hP.1; ⟨h'.1, h'.2.1, hP.2, h'.2.2⟩,
    fun hP => ⟨h.2 ⟨hP.1, hP.2.1, hP.2.2.2⟩, hP.2.2.1⟩⟩

/-! ### Two families -/

/-- A periodic domain that is zero at one point of every region is zero. -/
theorem eq_zero_of_regions {D : PointedDiagram} {P : D.Surface → ℤ} (hP : P ∈ periodicDomains D)
    (h : ∀ p ∈ univ \ (circleSet D.lower ∪ circleSet D.upper), ∃ q,
      q ∈ connectedComponentIn (univ \ (circleSet D.lower ∪ circleSet D.upper)) p ∧ P q = 0) :
    P = 0 := by
  funext p
  by_cases hp : p ∈ circleSet D.lower ∪ circleSet D.upper
  · exact hP.2 p hp
  · obtain ⟨q, hq, h0⟩ := h p ⟨mem_univ p, hp⟩
    exact (hP.1.1 p ⟨mem_univ p, hp⟩ q hq).symm.trans h0

/-- Value. The diagrams of genus one of the three-sphere, with `H₂(S³) = 0`, have no periodic domain
but zero. -/
theorem periodicDomains_crossDiagram (a : ℝ) (ha : Circle.exp a ≠ 1) :
    periodicDomains (crossDiagram a ha) = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).2 fun P hP => eq_zero_of_regions hP fun p hp =>
    ⟨(crossDiagram a ha).w 0, ?_, hP.1.2.1 _ ⟨0, rfl⟩⟩
  have heq : (univ : Set AngleTorus) \ (circleSet (TorusCircles.meridianCurve (Circle.exp Real.pi)) ∪
      circleSet (TorusCircles.longitudeCurve (Circle.exp a))) =
      (({Circle.exp a}ᶜ : Set Circle) ×ˢ ({Circle.exp Real.pi}ᶜ : Set Circle)) := by
    ext q
    exact ⟨fun h => ⟨fun e => h.2 (Or.inr (TorusCircles.mem_longitude.2 e)),
      fun e => h.2 (Or.inl (TorusCircles.mem_meridian.2 e))⟩,
      fun h => ⟨trivial, fun e => e.elim (fun e => h.2 (TorusCircles.mem_meridian.1 e))
        fun e => h.1 (TorusCircles.mem_longitude.1 e)⟩⟩
  have hconn : IsPreconnected ((univ : Set AngleTorus) \
      (circleSet (TorusCircles.meridianCurve (Circle.exp Real.pi)) ∪
        circleSet (TorusCircles.longitudeCurve (Circle.exp a)))) := by
    rw [heq]
    exact (TorusCircles.isPreconnected_circle_compl _).prod
      (TorusCircles.isPreconnected_circle_compl _)
  exact hconn.subset_connectedComponentIn hp subset_rfl
    ⟨mem_univ _, (crossDiagram a ha).w_notMem 0⟩

/-- The middles of the two bigons are off the circles, and the difference of the bigons is `1` and
`-1` there. -/
theorem weight_bigonPoint :
    (TorusBigon.bigonPoint ∈ (circles bigonDiagram)ᶜ ∧ TorusBigon.weight TorusBigon.bigonPoint = 1) ∧
      TorusBigon.bigonPoint' ∈ (circles bigonDiagram)ᶜ ∧
        TorusBigon.weight TorusBigon.bigonPoint' = -1 := by
  have hπ := Real.pi_gt_three
  have m1 := TorusBigon.mk_exp_notMem (x := 1 / 2) (y := Real.pi / 2) (by norm_num)
    (by rw [abs_of_pos] <;> linarith) (by norm_num)
    (by rw [Real.sin_pi_div_two, abs_lt]; exact ⟨by linarith, by linarith⟩)
  have m2 := TorusBigon.mk_exp_notMem (x := -(1 / 2)) (y := -(Real.pi / 2)) (by norm_num)
    (by rw [abs_neg, abs_of_pos] <;> linarith) (by norm_num)
    (by rw [Real.sin_neg, Real.sin_pi_div_two, abs_lt]; exact ⟨by linarith, by linarith⟩)
  refine ⟨⟨m1.2, ?_⟩, m2.2, ?_⟩
  · have ha : TorusBigon.angle TorusBigon.bigonPoint = 1 / 2 :=
      Circle.arg_exp (by linarith) (by linarith)
    have hh : TorusBigon.height TorusBigon.bigonPoint = 1 := by
      simp [TorusBigon.height, TorusBigon.bigonPoint, AngleTorus.mk, Circle.coe_exp]
    norm_num [TorusBigon.weight, ha, hh]
  · have ha : TorusBigon.angle TorusBigon.bigonPoint' = -(1 / 2) :=
      Circle.arg_exp (by linarith) (by linarith)
    have hh : TorusBigon.height TorusBigon.bigonPoint' = -1 := by
      rw [TorusBigon.height, TorusBigon.bigonPoint']
      show ((Circle.exp (-(Real.pi / 2)) : Circle) : ℂ).im = -1
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_pi_div_two]
    norm_num [TorusBigon.weight, ha, hh]

/-- The basepoint lies outside both bigons. -/
theorem weight_secondPoint : TorusBigon.weight secondPoint = 0 := by
  have hπ := Real.pi_pos
  have ha : TorusBigon.angle secondPoint = Real.pi / 2 :=
    Circle.arg_exp (by linarith) (by linarith)
  have hh : TorusBigon.height secondPoint = 0 := by
    simp [TorusBigon.height, secondPoint, AngleTorus.mk]
  rw [TorusBigon.weight, ha, hh, if_pos (by positivity), sub_self]

/-- The point `(π, 0)` is off both circles. -/
theorem basepoint_notMem : TorusBigon.basepoint ∉
    circleSet TorusBigon.lowerCurve ∪ circleSet TorusBigon.upperCurve := by
  have hπ := Real.pi_pos
  have h := TorusBigon.mk_exp_notMem (x := Real.pi) (y := 0) hπ.ne'
    (by rw [abs_of_pos hπ]; linarith) (by simp [hπ.ne'])
    (by rw [Real.sin_zero, sub_zero, abs_of_pos hπ]; linarith)
  rw [Circle.exp_zero] at h
  exact h.2

/-- Value. The diagram of `S² × S¹` with two bigons has an infinite cyclic group of periodic
domains, as `H₂(S² × S¹)` is: the difference of the two bigons generates it. -/
theorem periodicDomains_bigonDiagram :
    ∃ P, periodicDomains bigonDiagram = AddSubgroup.zmultiples P ∧ P TorusBigon.bigonPoint = 1 ∧
      P TorusBigon.bigonPoint' = -1 ∧ P secondPoint = 0 := by
  set W : AngleTorus → ℤ := (circles bigonDiagram)ᶜ.indicator TorusBigon.weight with hW
  obtain ⟨⟨h1, h1'⟩, h2, h2'⟩ := weight_bigonPoint
  have e1 : W TorusBigon.bigonPoint = 1 := by rw [hW, indicator_of_mem h1, h1']
  have e2 : W TorusBigon.bigonPoint' = -1 := by rw [hW, indicator_of_mem h2, h2']
  have hmem : W ∈ periodicDomains bigonDiagram := by
    refine indicator_mem bigonDiagram ⟨TorusBigon.isPeriodicDomain_weight.1, ?_,
      TorusBigon.isPeriodicDomain_weight.2.2⟩
    rintro _ ⟨m, rfl⟩
    exact weight_secondPoint
  have e0 : ∀ P ∈ periodicDomains bigonDiagram, P TorusBigon.basepoint = 0 := fun P hP => by
    have h := TorusBigon.mem_connectedComponentIn (q := secondPoint)
      ⟨mem_univ _, bigonDiagram.w_notMem 0⟩
    rw [weight_secondPoint, if_pos rfl] at h
    exact (hP.1.1 _ ⟨mem_univ _, basepoint_notMem⟩ _ h).symm.trans (hP.1.2.1 _ ⟨0, rfl⟩)
  refine ⟨W, le_antisymm (fun P hP => ?_) (AddSubgroup.zmultiples_le_of_mem hmem), e1, e2,
    hmem.1.2.1 _ ⟨0, rfl⟩⟩
  have key : ∀ Q ∈ periodicDomains bigonDiagram, Q TorusBigon.bigonPoint = 0 →
      0 ≤ Q TorusBigon.bigonPoint' → Q = 0 := by
    intro Q hQ hQ1 hQ2
    refine (isAdmissible_iff _).1 isAdmissible_bigonDiagram Q hQ fun p => ?_
    by_cases hp : p ∈ circles bigonDiagram
    · exact (hQ.2 p hp).ge
    · obtain ⟨z, hz, hzp⟩ := TorusBigon.exists_mem_connectedComponentIn (q := p) ⟨mem_univ p, hp⟩
      rw [← hQ.1.1 p ⟨mem_univ p, hp⟩ z hzp]
      rcases hz with rfl | rfl | rfl
      exacts [(e0 Q hQ).ge, hQ1.ge, hQ2]
  set k := P TorusBigon.bigonPoint with hk
  have hQ : P - k • W ∈ periodicDomains bigonDiagram :=
    sub_mem hP (AddSubgroup.zsmul_mem _ hmem k)
  have hQ1 : (P - k • W) TorusBigon.bigonPoint = 0 := by simp [e1, hk]
  have hQ0 : P - k • W = 0 := by
    rcases le_total 0 ((P - k • W) TorusBigon.bigonPoint') with h | h
    · exact key _ hQ hQ1 h
    · exact neg_eq_zero.1 (key _ (neg_mem hQ) (neg_eq_zero.2 hQ1) (neg_nonneg.2 h))
  exact ⟨k, (sub_eq_zero.1 hQ0).symm⟩

/-- Non-example. The whole surface is no periodic domain: its coefficient at the basepoints is
one. -/
theorem whole_surface_notMem (D : PointedDiagram) (m : Fin D.k) :
    (circles D)ᶜ.indicator 1 ∉ periodicDomains D := fun h => by
  have := h.1.2.1 _ ⟨m, rfl⟩
  rw [indicator_of_mem (s := (circles D)ᶜ) (D.w_notMem m)] at this
  exact one_ne_zero this

/-- Non-example. A single bigon is no periodic domain: its boundary is not a sum of whole
circles. -/
theorem bigon_notMem {P : AngleTorus → ℤ} (h : P TorusBigon.bigonPoint = 1)
    (h' : P TorusBigon.bigonPoint' = 0) : P ∉ periodicDomains bigonDiagram := fun hP => by
  obtain ⟨Q, hQ, h1, h2, -⟩ := periodicDomains_bigonDiagram
  rw [hQ] at hP
  obtain ⟨k, rfl⟩ := hP
  simp [h1] at h
  simp [h2] at h'
  omega

/-! ### Several families -/

/-- Link. For two families the multi-periodic domains are the periodic domains of the pair. -/
theorem multiPeriodicDomains_two (E : MultiDiagram 2) :
    multiPeriodicDomains E = periodicDomains (E.pair 0 1 (by decide)) := by
  ext P
  refine and_congr (isMultiPeriodicDomain_two_iff E P) ⟨fun h p hp => hp.elim (h 0 p) (h 1 p),
    fun h i p hp => h p ?_⟩
  fin_cases i
  exacts [Or.inl hp, Or.inr hp]

/-- Every function that satisfies the conditions on a multi-periodic domain off the circles gives
one multi-periodic domain, zero on the circles. -/
theorem indicator_mem_multi {n : ℕ} (D : MultiDiagram n) {P : D.Surface → ℤ}
    (hP : D.IsMultiPeriodicDomain P) :
    (⋃ i, circleSet (D.curve i))ᶜ.indicator P ∈ multiPeriodicDomains D := by
  refine ⟨fun i => periodicDomain_congr (fun x hx => ?_) ?_ (hP i),
    fun i p hp => indicator_of_notMem (notMem_compl_iff.2 (mem_iUnion.2 ⟨i, hp⟩)) _⟩
  · refine (indicator_of_mem (s := (⋃ i, circleSet (D.curve i))ᶜ) (fun h => hx.2 ?_) P).symm
    rwa [iUnion_circleSet_eq D i] at h
  · rintro _ ⟨m, rfl⟩
    rw [indicator_of_mem (s := (⋃ i, circleSet (D.curve i))ᶜ)
      fun h => (mem_iUnion.1 h).elim (D.w_notMem m)]
    exact (hP i).2.1 _ ⟨m, rfl⟩

/-- Link. A multi-diagram is admissible exactly when every multi-periodic domain but zero has
coefficients of both signs. -/
theorem isAdmissible_multi_iff {n : ℕ} (D : MultiDiagram n) :
    D.IsAdmissible ↔ ∀ P ∈ multiPeriodicDomains D, P ≠ 0 → (∃ p, 0 < P p) ∧ ∃ p, P p < 0 := by
  constructor
  · intro h P hP h0
    obtain ⟨p, hp⟩ := Function.ne_iff.1 h0
    obtain ⟨⟨x, -, hx⟩, y, -, hy⟩ := h P hP.1 ⟨p, fun hpc =>
      hp ((mem_iUnion.1 hpc).elim fun i hi => hP.2 i p hi), hp⟩
    exact ⟨⟨x, hx⟩, y, hy⟩
  · intro h P hP ⟨p, hp, hp0⟩
    have key : ∀ x, (⋃ i, circleSet (D.curve i))ᶜ.indicator P x ≠ 0 →
        x ∉ (⋃ i, circleSet (D.curve i)) ∧ (⋃ i, circleSet (D.curve i))ᶜ.indicator P x = P x :=
      fun x hx => ⟨mem_of_indicator_ne_zero hx, indicator_of_mem (mem_of_indicator_ne_zero hx) _⟩
    obtain ⟨⟨x, hx⟩, y, hy⟩ := h _ (indicator_mem_multi D hP) fun h0 => hp0 (by
      rw [← indicator_of_mem (s := (⋃ i, circleSet (D.curve i))ᶜ) hp P]
      exact congrFun h0 p)
    exact ⟨⟨x, (key x hx.ne').1, (key x hx.ne').2 ▸ hx⟩, y, (key y hy.ne).1, (key y hy.ne).2 ▸ hy⟩

/-- Value. Any two of the three circles of the torus triple, a triple diagram of the projective
plane, have no periodic domain but zero. -/
theorem periodicDomains_torusTriple_pair (i j : Fin 3) (h : i ≠ j) :
    periodicDomains (TorusTriple.diagram.pair i j h) = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).2 fun P hP => eq_zero_of_regions hP fun p hp => ?_
  have hcl : ∀ l : Fin 3, IsClosed (circleSet (TorusTriple.diagram.curve l)) :=
    isClosed_circleSet TorusTriple.diagram
  obtain ⟨z, hz, hzoff⟩ := exists_off TorusTriple.diagram
    (U := univ \ (circleSet (TorusTriple.diagram.curve i) ∪ circleSet (TorusTriple.diagram.curve j)))
    (isOpen_univ.sdiff ((hcl i).union (hcl j))) hp
  refine ⟨z, hz, ?_⟩
  have hP' : IsPeriodicDomain univ (⋃ _ : Fin 1, range (TorusTriple.curve i))
      (⋃ _ : Fin 1, range (TorusTriple.curve j)) (range TorusTriple.diagram.w) P := hP.1
  rw [iUnion_const, iUnion_const] at hP'
  rw [eq_of_pair_periodic h hP' (by simpa using hzoff)
    (TorusTriple.regionSet_subset 1 TorusTriple.basepoint_mem)]
  exact hP'.2.1 _ ⟨0, rfl⟩

/-- Value. The triply periodic domains of the torus triple are the multiples of the difference of
its two triangles, as the second homology of the projective plane is infinite cyclic. -/
theorem multiPeriodicDomains_torusTriple :
    ∃ P, multiPeriodicDomains TorusTriple.diagram = AddSubgroup.zmultiples P ∧
      ∀ r, ∀ p ∈ TorusTriple.regionSet r, P p = ![1, 0, -1] r := by
  have hU : ∀ x : AngleTorus, x ∉ (⋃ i, circleSet (TorusTriple.diagram.curve i)) ↔
      x ∉ ⋃ j, range (TorusTriple.curve j) := fun x => by simp [circleSet]
  set W : AngleTorus → ℤ :=
    (⋃ i, circleSet (TorusTriple.diagram.curve i))ᶜ.indicator TorusTriple.domain with hW
  have hWr : ∀ r, ∀ p ∈ TorusTriple.regionSet r, W p = ![1, 0, -1] r := fun r p hp => by
    rw [hW, indicator_of_mem ((hU p).2 (TorusTriple.regionSet_subset r hp)),
      TorusTriple.domain_of_mem_regionSet hp]
  have hmem : W ∈ multiPeriodicDomains TorusTriple.diagram :=
    indicator_mem_multi _ TorusTriple.isMultiPeriodicDomain_domain
  refine ⟨W, le_antisymm (fun P hP => ?_) (AddSubgroup.zmultiples_le_of_mem hmem), hWr⟩
  have hper : ∀ i, IsPeriodicDomain univ (range (TorusTriple.curve i)) (TorusTriple.others i)
      (range TorusTriple.diagram.w) P := fun i => by
    have h : IsPeriodicDomain univ (⋃ _ : Fin 1, range (TorusTriple.curve i))
        (⋃ j ∈ {j : Fin 3 | j ≠ i}, ⋃ _ : Fin 1, range (TorusTriple.curve j))
        (range TorusTriple.diagram.w) P := hP.1 i
    rwa [(TorusTriple.union_others i).1, (TorusTriple.union_others i).2] at h
  have hconst : ∀ x ∈ (⋃ j, range (TorusTriple.curve j))ᶜ,
      ∀ y ∈ connectedComponentIn (⋃ j, range (TorusTriple.curve j))ᶜ x, P y = P x :=
    fun x hx y hy => by
      refine (hper 0).1 x ?_ y ?_ <;>
        rw [TorusTriple.range_union_others, ← compl_eq_univ_sdiff] <;> assumption
  have h1 : P TorusTriple.basepoint = 0 := (hper 0).2.1 _ ⟨0, rfl⟩
  have h₀ := mem_regionSet_one_one
  set p₀ := AngleTorus.proj ⟨1, 1⟩
  refine ⟨P p₀, funext fun p => ?_⟩
  show P p₀ • W p = P p
  by_cases hp : p ∈ ⋃ i, circleSet (TorusTriple.diagram.curve i)
  · rw [hW, indicator_of_notMem (notMem_compl_iff.2 hp), smul_zero]
    exact ((mem_iUnion.1 hp).elim fun i hi => hP.2 i p hi).symm
  · obtain ⟨r, hr⟩ := TorusTriple.exists_mem_regionSet ((hU p).1 hp)
    rw [hWr r p hr]
    fin_cases r
    · simpa using TorusTriple.eq_of_mem_regionSet hconst hr h₀
    · simpa using h1.symm.trans (TorusTriple.eq_of_mem_regionSet hconst hr TorusTriple.basepoint_mem)
    · have := TorusTriple.crossing_relation (hper 1) h₀ TorusTriple.basepoint_mem hr
      simp
      omega

/-- Example. Triply periodic domains need not be sums of doubly periodic ones: a triple diagram can
have some other than zero while none of its pairs has. -/
theorem exists_pairs_trivial : ∃ E : MultiDiagram 3,
    (∀ i j h, periodicDomains (E.pair i j h) = ⊥) ∧ multiPeriodicDomains E ≠ ⊥ := by
  obtain ⟨P, hP, hr⟩ := multiPeriodicDomains_torusTriple
  refine ⟨TorusTriple.diagram, periodicDomains_torusTriple_pair, fun h => ?_⟩
  rw [hP, AddSubgroup.zmultiples_eq_bot] at h
  have := hr 0 _ mem_regionSet_one_one
  rw [h] at this
  exact zero_ne_one this

end Published2.PeriodicDomainsSanity
