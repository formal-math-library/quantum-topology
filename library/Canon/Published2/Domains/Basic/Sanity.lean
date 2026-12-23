/-
Tests of two-chains and domains between generators.
-/
import Canon.Lemmas.FloerAnalysis.HS.DomainCorners
import Canon.Lemmas.Links2.Domains.Endpoints
import Canon.Lemmas.Links2.Domains.Square
import Canon.Lemmas.Links3.HeegaardDiagram.Domains
import Canon.Published2.Domains.Basic

/-! The unit square between four lines is a domain from two of its corners to the other two.  The
domain of a class of Whitney disks from `x` to `y` is a domain from `x` to `y`.

The two-chains are the formal sums of regions of `Published3.HeegaardDiagram.TwoChain`, and the
domains from `x` to `y` are the elements of `Published3.HeegaardDiagram.domains`. -/

namespace Published2.DomainsSanity

noncomputable section

open Set Complex

open FloerAnalysis HeegaardFloer HeegaardFloer.CurveFamily Published2.Domains

open scoped Manifold

/-! ### The unit square -/

/-- The open unit square is a two-chain of the plane cut along the four lines. -/
theorem isTwoChain_square :
    IsTwoChain (curveUnion horizontal ∪ curveUnion vertical) squareDomain :=
  ⟨fun _ hp => squareDomain_eq_zero hp, fun _ hp _ hq => squareDomain_eq_of_mem hp hq⟩

/-- Half of the unit square is no two-chain. -/
theorem not_isTwoChain_half : ¬ IsTwoChain (curveUnion horizontal ∪ curveUnion vertical)
    (indicator {z | z.re < 1 / 2} squareDomain) := by
  intro h
  have hsq : ∀ z ∈ openSquare, z ∈ (curveUnion horizontal ∪ curveUnion vertical)ᶜ := by
    rintro z ⟨⟨h0, h1⟩, h2, h3⟩
    rw [mem_compl_iff, mem_union, mem_curveUnion_horizontal, mem_curveUnion_vertical]
    simp [h0.ne', h1.ne, h2.ne', h3.ne]
  have hp : (1 / 4 + 1 / 2 * I : ℂ) ∈ openSquare := by
    constructor <;> simp <;> norm_num
  have hq : (3 / 4 + 1 / 2 * I : ℂ) ∈ openSquare := by
    constructor <;> simp <;> norm_num
  have hconn : IsPreconnected openSquare := by
    refine Convex.isPreconnected (s := openSquare) ?_
    exact ((convex_Ioo (0 : ℝ) 1).linear_preimage reLm).inter
      ((convex_Ioo (0 : ℝ) 1).linear_preimage imLm)
  have := h.2 _ (hsq _ hp) _ (hconn.subset_connectedComponentIn hp hsq hq)
  rw [indicator_of_notMem, indicator_of_mem, squareDomain, if_pos hp] at this
  · exact zero_ne_one this
  · simp; norm_num
  · simp; norm_num

open Classical in
/-- The part of the boundary of the square on the horizontal lines ends in the corners `1` and `i`
and starts in the corners `0` and `1 + i`. -/
theorem hasEndpoints_square_iff {c : ℂ → ℤ} :
    HasEndpoints (curveUnion horizontal) (curveUnion vertical) squareDomain c ↔
      ∀ p, c p = (SymmetricProductSpace.points endCorners).count p -
        (SymmetricProductSpace.points startCorners).count p := by
  have key : HasEndpoints (curveUnion horizontal) (curveUnion vertical) squareDomain fun p =>
      (SymmetricProductSpace.points endCorners).count p -
        (SymmetricProductSpace.points startCorners).count p := by
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · beta_reduce
      rw [(count_corners_of_notMem hp).1, (count_corners_of_notMem hp).2, sub_self]
    · obtain ⟨χ, hχ, ⟨L, hL, hd⟩, e⟩ := exists_chart_square hp (.inl rfl)
      exact ⟨χ, hχ, ⟨L, hL, by rw [hd]; norm_num⟩, by rw [e, one_mul]⟩
  exact ⟨fun h => congrFun (h.unique isTwoChain_square.2 key), fun h => (funext h).symm ▸ key⟩

/-- The unit square is a domain from the corners `0` and `1 + i` to the corners `1` and `i`. -/
theorem isConnectingDomain_square :
    IsConnectingDomain horizontal vertical ∅ startCorners endCorners squareDomain :=
  ⟨isTwoChain_square, fun _ h => h.elim, hasEndpoints_square_iff.2 fun _ => rfl⟩

/-- It is not a domain in the other direction. -/
theorem not_isConnectingDomain_square_symm :
    ¬ IsConnectingDomain horizontal vertical ∅ endCorners startCorners squareDomain := by
  classical
  intro h
  have := hasEndpoints_square_iff.1 h.2.2 0
  simp [(count_corners 0).1, (count_corners 0).2, Complex.ext_iff] at this

/-- With a basepoint in the square it is not a domain that avoids the basepoints. -/
theorem not_isConnectingDomain_square_basepoint :
    ¬ IsConnectingDomain horizontal vertical {(1 + I) / 2} startCorners endCorners squareDomain :=
      by
  intro h
  have := h.2.1 _ rfl
  rw [squareDomain, if_pos] at this
  · exact one_ne_zero this
  · constructor <;> simp <;> norm_num

/-! ### End points -/

section Links

/-- Where no other curves cross, the boundary of a two-chain has no end points. -/
theorem hasEndpoints_empty_iff {A : Set ℂ} {f c : ℂ → ℤ} : HasEndpoints A ∅ f c ↔ c = 0 :=
  ⟨fun h => funext fun p => h.1 p fun hp => hp.2, fun h => ⟨fun _ _ => congrFun h _, fun _ hp =>
    hp.2.elim⟩⟩

variable {S : Type*} [TopologicalSpace S] {A B C : Set S} {f g : S → ℤ}

/-- The coefficients of the regions determine a two-chain. -/
theorem eq_of_isTwoChain (hf : IsTwoChain C f) (hg : IsTwoChain C g) (h : ∀ p ∉ C, f p = g p) :
    f = g :=
  funext fun p => by_cases (fun hp => (hf.1 p hp).trans (hg.1 p hp).symm) (h p)

/-- The constant one is no two-chain when there are curves: the sum of all regions is zero on
them. -/
theorem isTwoChain_one_iff : (IsTwoChain C fun _ => 1) ↔ C = ∅ :=
  ⟨fun h => eq_empty_of_forall_notMem fun p hp => one_ne_zero (h.1 p hp), fun h =>
    ⟨fun _ hp => (h ▸ hp : _ ∈ (∅ : Set S)).elim, fun _ _ _ _ => rfl⟩⟩

variable {d : ℕ} {x y z : SymmetricProductSpace S d}

/-- The two-chains of two families of curves are the functions of the multiplicities of the formal
sums of regions, when there are finitely many of these. -/
theorem isTwoChain_iff_exists_multiplicity {a b : Fin d → Set S}
    [Finite (Published3.HeegaardDiagram.Region a b)] :
    IsTwoChain (curveUnion a ∪ curveUnion b) f ↔
      ∃ φ : Published3.HeegaardDiagram.TwoChain a b, φ.multiplicity = f := by
  constructor
  · intro hf
    obtain ⟨φ, hφ⟩ := Published3.HeegaardDiagram.TwoChain.exists_multiplicity_eq hf.2
    refine ⟨φ, funext fun p => ?_⟩
    by_cases hp : p ∈ offCurves a b
    · exact hφ p hp
    · rw [φ.multiplicity_of_notMem hp, hf.1 p (not_notMem.1 hp)]
  · rintro ⟨φ, rfl⟩
    exact ⟨fun p hp => φ.multiplicity_of_notMem fun h => h hp, φ.multiplicity_const⟩

variable [ChartedSpace ℂ S]

/-- A two-chain has only one zero-chain of end points. -/
theorem hasEndpoints_unique {c c' : S → ℤ} (hf : IsTwoChain (A ∪ B) f) (h : HasEndpoints A B f c)
    (h' : HasEndpoints A B f c') : c = c' :=
  h.unique hf.2 h'

/-- Domains can be composed. -/
theorem isConnectingDomain_add {a b : Fin d → Set S} {w : Set S}
    (hf : IsConnectingDomain a b w x y f) (hg : IsConnectingDomain a b w y z g) :
    IsConnectingDomain a b w x z (f + g) := by
  classical
  refine ⟨⟨fun p hp => ?_, fun p hp q hq =>
    congrArg₂ (· + ·) (hf.1.2 p hp q hq) (hg.1.2 p hp q hq)⟩, fun p hp => ?_, ?_⟩
  · rw [Pi.add_apply, hf.1.1 p hp, hg.1.1 p hp, add_zero]
  · rw [Pi.add_apply, hf.2.1 p hp, hg.2.1 p hp, add_zero]
  · convert hf.2.2.add hg.1.2 hg.2.2 using 1
    funext p
    simp only [Pi.add_apply]
    ring

open Classical in
omit [ChartedSpace ℂ S] in
/-- A tuple on some curves has no point off them. -/
theorem count_eq_zero {γ : Fin d → Set S} (hx : x ∈ torus γ) {p : S} (hp : p ∉ curveUnion γ) :
    (SymmetricProductSpace.points x).count p = 0 := by
  obtain ⟨P, hP, rfl⟩ := hx
  rw [DomainBoundary.count_points_mk, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro k - rfl
  exact hp (mem_iUnion.2 ⟨k, hP k⟩)

variable [RiemannSurface S] [Nonempty S] {a b : Fin d → Circle → S}

/-- The domain of a class of Whitney disks from `x` to `y`, with the value zero on the curves, is a
domain from `x` to `y`, and it avoids the basepoints at which the class has multiplicity zero. -/
theorem isConnectingDomain_of_isDomain (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b) {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y}
    (hf : IsDomain (range ∘ a) (range ∘ b) φ f) {k : ℕ} {w : Fin k → S}
    (hw : ∀ i, w i ∈ offCurves (range ∘ a) (range ∘ b)) (hφ : IsWFree (range ∘ a) (range ∘ b) w φ) :
    IsConnectingDomain (range ∘ a) (range ∘ b) (range w) x y
      ((curveUnion (range ∘ a) ∪ curveUnion (range ∘ b))ᶜ.indicator f) := by
  classical
  refine isConnectingDomain_indicator_iff.2 ⟨fun p hp q hq => hf.eq_of_mem_connectedComponentIn
    (fun k => (isCompact_range (ha.continuous k)).isClosed)
    (fun k => (isCompact_range (hb.continuous k)).isClosed) hp hq, ?_, fun p hp => ?_, fun p hp =>
      ?_⟩
  · rintro _ ⟨i, rfl⟩ -
    exact ((hf _ (hw i) 0).1 ((hφ i 0).2 rfl)).symm
  · obtain ⟨⟨u, hx, hy, hα, hβ⟩, -⟩ := Quot.exists_rep φ
    have hI : I ∈ Metric.closedBall (0 : ℂ) 1 := by simp
    have hnI : -I ∈ Metric.closedBall (0 : ℂ) 1 := by simp
    have hxα := hx ⟨_, hnI⟩ rfl ▸ hα ⟨_, hnI⟩ (by simp) (by simp)
    have hxβ := hx ⟨_, hnI⟩ rfl ▸ hβ ⟨_, hnI⟩ (by simp) (by simp)
    have hyα := hy ⟨_, hI⟩ rfl ▸ hα ⟨_, hI⟩ (by simp) (by simp)
    have hyβ := hy ⟨_, hI⟩ rfl ▸ hβ ⟨_, hI⟩ (by simp) (by simp)
    beta_reduce
    rcases not_and_or.1 hp with hp | hp
    · rw [count_eq_zero hxα hp, count_eq_zero hyα hp, sub_self]
    · rw [count_eq_zero hxβ hp, count_eq_zero hyβ hp, sub_self]
  · obtain ⟨Ψ, hΨ, hax, e⟩ := hf.hasCorners ha hb hab p hp
    obtain ⟨hc, hL⟩ := exists_chart_of_isStraightening one_ne_zero hΨ hax
    refine ⟨_, hc, hL, ?_⟩
    rw [CornerChart.alternatingSum] at e
    linarith

omit [Nonempty S] in
/-- The domains from a generator to itself that avoid the basepoints are the periodic domains, with
the value zero on the curves. -/
theorem isConnectingDomain_self_iff (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b) {w : Set S} : IsConnectingDomain (range ∘ a) (range ∘ b) w x x f ↔
      (∀ p ∈ (⋃ k, range (a k)) ∪ ⋃ k, range (b k), f p = 0) ∧
        Manifold3.IsPeriodicDomain univ (⋃ k, range (a k)) (⋃ k, range (b k)) w f := by
  classical
  rw [← hasEndpoints_zero_iff]
  · simp only [IsConnectingDomain, sub_self]
    rfl
  · rintro p ⟨hp, hp'⟩
    obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    obtain ⟨j, v, hjv⟩ := mem_iUnion.1 hp'
    obtain ⟨φ', rfl⟩ := Circle.exp_surjective v
    obtain ⟨-, -, Ψ, -, -, -, -, hΨ, -, -, -, hax⟩ := exists_straightening_crossing
      (n := 1) one_ne_zero ha hb hab ha.contMDiff hb.contMDiff hjv.symm (U := univ) Filter.univ_mem
    exact ⟨_, exists_chart_of_isStraightening one_ne_zero hΨ hax⟩

omit [Nonempty S] in
/-- On a Heegaard diagram of smooth curves the domains from `x` to `y` are those of
`Published3.HeegaardDiagram.domains`, which are formal sums of regions, for the orientation of the
complex curve. -/
theorem isConnectingDomain_multiplicity_iff {o : Manifold.Orientation 𝓘(ℝ, ℂ) S}
    (ho : ∀ x, o.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b) {k : ℕ} {w : Fin k → S}
    (φ : Published3.HeegaardDiagram.TwoChain (range ∘ a) (range ∘ b)) :
    IsConnectingDomain (range ∘ a) (range ∘ b) (range w) x y φ.multiplicity ↔
      φ ∈ Published3.HeegaardDiagram.domains o (range ∘ a) (range ∘ b) w x y := by
  classical
  refine (and_iff_right ⟨fun p hp => φ.multiplicity_of_notMem fun h => h hp,
    φ.multiplicity_const⟩).trans (and_comm.trans (and_congr ?_ forall_mem_range))
  have hcross : ∀ p ∈ curveUnion (range ∘ a) ∩ curveUnion (range ∘ b), ∀ c,
      Manifold3.IsCrossingChart univ (curveUnion (range ∘ a)) (curveUnion (range ∘ b)) p c →
      (∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (fun z => chartAt ℂ p (c.symm z : S)) L 0 ∧ 0 < L.det) →
      φ.alphaBoundary o p = φ.multiplicity (quadrantPoint c 1) +
        φ.multiplicity (quadrantPoint c 3) - φ.multiplicity (quadrantPoint c 0) -
          φ.multiplicity (quadrantPoint c 2) := by
    rintro p - c hc ⟨L, hL, hd⟩
    rw [φ.alphaBoundary_eq hc (Published3.HeegaardDiagram.isPositiveChart_of_hasFDerivAt ho
      (by rw [hc.1]; simp) (by rwa [hc.2.1]) hd), CornerChart.alternatingSum]
    ring
  have hoff : ∀ p ∉ curveUnion (range ∘ a) ∩ curveUnion (range ∘ b), φ.alphaBoundary o p = 0 :=
    fun p hp => φ.alphaBoundary_of_not_isCrossing fun h =>
      hp (Published3.HeegaardDiagram.mem_intersectionPoints_of_isCrossing h)
  constructor
  · refine fun h p => ?_
    by_cases hp : p ∈ curveUnion (range ∘ a) ∩ curveUnion (range ∘ b)
    · obtain ⟨c, hc, hL, e⟩ := h.2 p hp
      rw [hcross p hp c hc hL, ← e]
    · rw [hoff p hp, ← h.1 p hp]
  · refine fun h => ⟨fun p hp => (h p).symm.trans (hoff p hp), fun p hp => ?_⟩
    obtain ⟨Ψ, hΨ, hax, -⟩ :=
      Published3.HeegaardDiagram.exists_straightening ho ha hb hab hp
    obtain ⟨hc, hL⟩ := exists_chart_of_isStraightening one_ne_zero hΨ hax
    exact ⟨_, hc, hL, (h p).symm.trans (hcross p hp _ hc hL)⟩

omit [Nonempty S] in
/-- When there are finitely many regions, as on a closed surface, these are all domains from `x` to
`y`. -/
theorem isConnectingDomain_iff_exists_mem_domains {o : Manifold.Orientation 𝓘(ℝ, ℂ) S}
    (ho : ∀ x, o.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b) {k : ℕ} {w : Fin k → S}
    [Finite (Published3.HeegaardDiagram.Region (range ∘ a) (range ∘ b))] :
    IsConnectingDomain (range ∘ a) (range ∘ b) (range w) x y f ↔
      ∃ φ ∈ Published3.HeegaardDiagram.domains o (range ∘ a) (range ∘ b) w x y,
        φ.multiplicity = f := by
  constructor
  · intro h
    obtain ⟨φ, rfl⟩ := isTwoChain_iff_exists_multiplicity.1 h.1
    exact ⟨φ, (isConnectingDomain_multiplicity_iff ho ha hb hab φ).1 h, rfl⟩
  · rintro ⟨φ, h, rfl⟩
    exact (isConnectingDomain_multiplicity_iff ho ha hb hab φ).2 h

end Links

end

end Published2.DomainsSanity
