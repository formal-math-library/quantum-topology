import Canon.Other.Proofs.Lemmas.Knot.Chain.Motion
import Canon.Other.Proofs.Lemmas.Knot.Chain.Push
import Canon.Other.Proofs.Lemmas.Skein.RibbonLinking.Placement
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Pushing a placed graph off itself

The curves of the flow of a placed graph meet only at common nodes and leave them in different
rays, and a field that points to the positive side of ribbons and squares leaves all their tangent
planes. So the pairing of the pushed flow with the flow is constant along a family of placements.

## Main statements

* `Canon.Skein.RibbonLinking.PlacedFamily.exists_positiveField`.
* `Canon.Skein.RibbonLinking.PlacedFamily.exists_eventually_eq`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein.RibbonLinking

open ChainLinking RibbonTangle GaussIntegral

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {T : Tangle κ Coupon} {Q : Placement T} {N : V → V}

lemma triple_smul_left (r r' : ℝ) (a b c : V) : triple (r • a) (r' • b) c = r * r' * triple a b c :=
    by
  simp [triple_def]; ring

lemma triple_swap (a b c : V) : triple b a c = -triple a b c := by
  simp [triple_def]; ring

/-- Off the plane of `a` and `b`, a multiple of a third vector is no combination of them. -/
lemma eq_zero_of_smul_add_smul_add {a b n : V} (h : 0 < triple a b n) {x y z : ℝ}
    (e : x • a + y • b + z • n = 0) : z = 0 := by
  have h0 := congrArg (triple a b) e
  rw [show triple a b (x • a + y • b + z • n) = z * triple a b n by simp [triple_def]; ring,
    show triple a b 0 = 0 by simp [triple_def]] at h0
  exact (mul_eq_zero.1 h0).resolve_right h.ne'

namespace Placement

lemma IsEmbedded.continuousOn_coreVelocity (h : Q.IsEmbedded) (e : T.Strand) :
    ContinuousOn (Q.coreVelocity e) (Icc 0 1) :=
  (h.smooth_core e).continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl

/-- A tangent vector of a square and the normal of the push vanish only both. -/
lemma square_transverse (hQ : Q.IsEmbedded) (hN : Q.IsPositiveField N) {c : Fin T.numCoupons}
    {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ × ℝ) 1) {w : ℝ × ℝ} {ε : ℝ}
    (h : Q.squareDeriv c q w + ε • N (Q.square c q) = 0) : w = 0 ∧ ε = 0 := by
  have hw : Q.squareDeriv c q w =
      w.1 • Q.squareDeriv c q (1, 0) + w.2 • Q.squareDeriv c q (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  have hε := eq_zero_of_smul_add_smul_add (hN.square c q hq) (hw ▸ h)
  refine ⟨hQ.injective_squareDeriv c q hq ?_, hε⟩
  rw [hε, zero_smul, add_zero] at h
  rw [h, map_zero]

/-- A tangent vector of a core and the normal of the push vanish only both. -/
lemma core_transverse (hQ : Q.IsEmbedded) (hN : Q.IsPositiveField N) {e : T.Strand} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {a ε : ℝ}
    (h : a • Q.coreVelocity e t + ε • N (Q.core e t) = 0) : a = 0 ∧ ε = 0 := by
  have hε := eq_zero_of_smul_add_smul_add (x := a) (y := 0) (z := ε) (hN.core e t ht)
      (by rw [zero_smul, add_zero]; exact h)
  refine ⟨?_, hε⟩
  rw [hε, zero_smul, add_zero] at h
  exact (smul_eq_zero.1 h).resolve_right fun h0 =>
    (hQ.independent e t ht).ne_zero 0 (by simpa using h0)

variable (hT : T.numEnds = 0)

lemma curve_end (hQ : Q.IsEmbedded) (hA : Q.IsAttached) (i : FlowPiece T) (b : Fin 2) :
    Q.curve i ((b : ℕ) : ℝ) = Q.position (flowEnd hT i b) := by
  rcases i with (i | i) | x
  · fin_cases b <;> simp [curve, flowEnd, position, (hQ.periodic i).1]
  · exact (hA i b _ (endpoint_eq hT i b)).position
  · fin_cases b <;> simp [curve, flowEnd, position, spoke]

/-- Two curves of the flow meet only at their ends, at one node. -/
lemma curve_eq_cases (hQ : Q.IsEmbedded) (hA : Q.IsAttached) {i j : FlowPiece T} {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (h : Q.curve i s = Q.curve j t) :
    (i = j ∧ s = t) ∨ ∃ b b' : Fin 2, s = ((b : ℕ) : ℝ) ∧ t = ((b' : ℕ) : ℝ) ∧
      flowEnd hT i b = flowEnd hT j b' := by
  have hspoke : ∀ (x : Σ c, (T.label c).Port) {r : ℝ}, r ∈ Icc (0 : ℝ) 1 →
      spoke ((T.label x.1).portPoint x.2) r ∈ Icc (0 : ℝ × ℝ) 1 :=
    fun x r hr => spoke_mem _ (portPoint_mem _ _) hr
  have hmixed : ∀ (e : T.Strand) (x : Σ c, (T.label c).Port) {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 →
      t ∈ Icc (0 : ℝ) 1 → Q.core e s = Q.curve (.inr x) t →
      ∃ b b' : Fin 2, s = ((b : ℕ) : ℝ) ∧ t = ((b' : ℕ) : ℝ) ∧
        flowEnd hT (.inl e) b = flowEnd hT (.inr x) b' := by
    intro e x s t hs ht h
    obtain ⟨k, rfl, hk⟩ := hQ.core_eq_square e s hs x.1 _ (hspoke x ht) h
    obtain ⟨b, rfl⟩ : ∃ b : Fin 2, s = ((b : ℕ) : ℝ) := by
      rcases hk with rfl | rfl
      exacts [⟨0, by simp⟩, ⟨1, by simp⟩]
    set y := portAt hT k b with hy
    have hp := hQ.injOn_square (x₁ := (y.1, (T.label y.1).portPoint y.2))
      (x₂ := (x.1, spoke ((T.label x.1).portPoint x.2) t)) (portPoint_mem _ _) (hspoke x ht)
      (((hA k b y (endpoint_eq hT k b)).position).symm.trans h)
    obtain ⟨c, p⟩ := x
    obtain ⟨c', p'⟩ := y
    simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl, hp⟩ := hp
    rcases spoke_dir_inj (T.label c') zero_le_one ht.1
        (show (1 : ℝ) • ((T.label c').portPoint p' - middlePoint) =
          t • ((T.label c').portPoint p - middlePoint) by rw [one_smul, hp, spoke]; abel)
      with ⟨h1, -⟩ | ⟨rfl, rfl⟩
    · exact absurd h1 one_ne_zero
    · exact ⟨b, 1, rfl, by simp, by simp [flowEnd, ← hy]⟩
  rcases i with e | x <;> rcases j with e' | x'
  · obtain ⟨rfl, rfl | ⟨l, rfl, hl⟩⟩ := hQ.core_eq e e' s hs t ht h
    · exact .inl ⟨rfl, rfl⟩
    · rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [.inr ⟨0, 1, by simp, by simp, rfl⟩, .inr ⟨1, 0, by simp, by simp, rfl⟩]
  · exact .inr (hmixed e x' hs ht h)
  · obtain ⟨b, b', e1, e2, e3⟩ := hmixed e' x ht hs h.symm
    exact .inr ⟨b', b, e2, e1, e3.symm⟩
  · obtain ⟨c, p⟩ := x
    obtain ⟨c', p'⟩ := x'
    have hp := hQ.injOn_square (x₁ := (c, spoke ((T.label c).portPoint p) s))
      (x₂ := (c', spoke ((T.label c').portPoint p') t)) (hspoke ⟨c, p⟩ hs) (hspoke ⟨c', p'⟩ ht) h
    simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl, hp⟩ := hp
    rcases spoke_dir_inj (T.label c) hs.1 ht.1 (add_left_cancel hp) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [.inr ⟨0, 0, by simp, by simp, by simp [flowEnd]⟩, .inl ⟨rfl, rfl⟩]

/-- Two different ends at one node leave it in different rays. -/
lemma ends_apart (hQ : Q.IsEmbedded) (hA : Q.IsAttached) (hN : Q.IsPositiveField N)
    {i j : FlowPiece T} {b b' : Fin 2} (hne : (i, b) ≠ (j, b'))
    (hnode : flowEnd hT i b = flowEnd hT j b') (x y ε : ℝ)
    (hx0 : b = 0 → 0 ≤ x) (hx1 : b = 1 → x ≤ 0) (hy0 : b' = 0 → 0 ≤ y) (hy1 : b' = 1 → y ≤ 0)
    (h : x • Q.velocity i ((b : ℕ) : ℝ) + ε • N (Q.curve i ((b : ℕ) : ℝ)) -
      y • Q.velocity j ((b' : ℕ) : ℝ) = 0) :
    x = 0 ∧ y = 0 ∧ ε = 0 := by
  have hport : ∀ (k : Fin T.numEdges) (b : Fin 2) (x y ε : ℝ), (b = 0 → 0 ≤ x) →
      (b = 1 → x ≤ 0) → y ≤ 0 →
      x • Q.velocity (.inl (.inr k)) ((b : ℕ) : ℝ) + ε • N (Q.curve (.inl (.inr k)) ((b : ℕ) : ℝ)) -
        y • Q.velocity (.inr (portAt hT k b)) 1 = 0 → x = 0 ∧ y = 0 ∧ ε = 0 := by
    intro k b x y ε hx0 hx1 hy h
    obtain ⟨-, harr, hpos, a, e, ha, -, hv, -⟩ := hA k b _ (endpoint_eq hT k b)
    set z := portAt hT k b
    obtain ⟨c, p⟩ := z
    have hq : spoke ((T.label c).portPoint p) 1 = (T.label c).portPoint p := by simp [spoke]
    have h' : Q.squareDeriv c ((T.label c).portPoint p)
        ((x * a) • (0, 1) - y • ((T.label c).portPoint p - middlePoint)) +
          ε • N (Q.square c ((T.label c).portPoint p)) = 0 := by
      simp only [velocity, curve, Sum.elim_inl, Sum.elim_inr, hq, hv, hpos, smul_smul] at h
      rw [map_sub, map_smul, map_smul]
      exact (sub_add_eq_add_sub _ _ _).trans h
    obtain ⟨hw, hε⟩ := square_transverse hQ hN (portPoint_mem _ _) h'
    have h1 := congrArg Prod.snd hw
    suffices hxy : x * a = 0 ∧ y = 0 by
      refine ⟨(mul_eq_zero.1 hxy.1).resolve_right fun h0 => ?_, hxy.2, hε⟩
      simp [h0] at ha
    simp only [CouponLabel.arrives] at harr
    rcases p with l | l <;>
      simp [CouponLabel.portEnd, CouponLabel.portPoint, middlePoint] at h1 harr ha <;>
      [cases hd : ((T.label c).bottom[(l : ℕ)]).2; cases hd : ((T.label c).top[(l : ℕ)]).2] <;>
      simp [hd] at harr ha
    all_goals
      fin_cases b <;> simp at harr hx0 hx1
      constructor <;> nlinarith
  rcases i with (i | i) | x₁ <;> rcases j with (j | j) | x₂
  · obtain rfl : i = j := by simpa [flowEnd] using hnode
    have hbb : b ≠ b' := fun e => hne (by rw [e])
    have hv : ∀ b : Fin 2, Q.velocity (.inl (.inl i)) ((b : ℕ) : ℝ) = Q.coreVelocity (.inl i) 0 ∧
        Q.curve (.inl (.inl i)) ((b : ℕ) : ℝ) = Q.core (.inl i) 0 := fun b => by
      fin_cases b <;> simp [velocity, curve, (hQ.periodic i).1, (hQ.periodic i).2.1]
    rw [(hv b).1, (hv b).2, (hv b').1] at h
    obtain ⟨hxy, hε⟩ := core_transverse hQ hN (left_mem_Icc.2 zero_le_one) (a := x - y) (ε := ε)
      (by rw [sub_smul]; exact (sub_add_eq_add_sub _ _ _).trans h)
    fin_cases b <;> fin_cases b' <;> simp at hbb hx0 hx1 hy0 hy1
    all_goals exact ⟨by linarith, by linarith, hε⟩
  · simp [flowEnd] at hnode
  · fin_cases b' <;> simp [flowEnd] at hnode
  · simp [flowEnd] at hnode
  · refine absurd ?_ hne
    have hp : portAt hT i b = portAt hT j b' := by simpa [flowEnd] using hnode
    have := T.endpoint.injective ((endpoint_eq hT i b).trans
      ((congrArg Sum.inl hp).trans (endpoint_eq hT j b').symm))
    simp only [Prod.mk.injEq] at this
    rw [this.1, this.2]
  · obtain ⟨rfl, rfl⟩ : b' = 1 ∧ x₂ = portAt hT i b := by
      fin_cases b' <;> simp [flowEnd] at hnode
      exact ⟨rfl, hnode.symm⟩
    exact hport i b x y ε hx0 hx1 (hy1 rfl) (by simpa using h)
  · fin_cases b <;> simp [flowEnd] at hnode
  · obtain ⟨rfl, rfl⟩ : b = 1 ∧ x₁ = portAt hT j b' := by
      fin_cases b <;> simp [flowEnd] at hnode
      exact ⟨rfl, hnode⟩
    have hpos : Q.curve (.inr (portAt hT j b')) 1 = Q.curve (.inl (.inr j)) ((b' : ℕ) : ℝ) := by
      rw [curve_end hT hQ hA, ← hnode, ← curve_end hT hQ hA]
      simp
    obtain ⟨h1, h2, h3⟩ := hport j b' y x (-ε) hy0 hy1 (hx1 rfl) (by
      rw [← neg_eq_zero, ← h, Fin.val_one, Nat.cast_one, hpos, neg_smul]
      abel)
    exact ⟨h2, h1, neg_eq_zero.1 h3⟩
  · obtain ⟨c, p⟩ := x₁
    obtain ⟨c', p'⟩ := x₂
    fin_cases b <;> fin_cases b' <;> simp [flowEnd] at hnode
    · subst hnode
      have hq : ∀ p : (T.label c).Port, spoke ((T.label c).portPoint p) 0 = middlePoint := fun p =>
          by
        simp [spoke]
      have h' : Q.squareDeriv c middlePoint (x • ((T.label c).portPoint p - middlePoint) -
          y • ((T.label c).portPoint p' - middlePoint)) + ε • N (Q.square c middlePoint) = 0 := by
        simp only [velocity, curve, Sum.elim_inr, Nat.cast_zero, hq] at h
        rw [map_sub, map_smul, map_smul]
        exact (sub_add_eq_add_sub _ _ _).trans h
      obtain ⟨hw, hε⟩ := square_transverse hQ hN
        (by norm_num [middlePoint, Prod.le_def]) h'
      rcases spoke_dir_inj (T.label c) (hx0 rfl) (hy0 rfl) (sub_eq_zero.1 hw) with
        ⟨hx, hy⟩ | ⟨rfl, -⟩
      exacts [⟨hx, hy, hε⟩, absurd rfl hne]
    · obtain ⟨rfl, hp⟩ := hnode
      obtain rfl := eq_of_heq hp
      exact absurd rfl hne

/-- The flow as a chain of curves that rest at their ends. -/
def flowChain (Q : Placement T) (deg : κ → ℤ) : Chain :=
  family (flowWeight T deg) fun i s => Q.curve i (flat s)

include hT in
lemma boundary_flowChain (hQ : Q.IsEmbedded) (hA : Q.IsAttached) (deg : κ → ℤ)
    (hbal : IsBalanced T deg) : boundary (Q.flowChain deg) = 0 := by
  have h := congrArg (Finsupp.mapDomain Q.position) (sum_flowWeight_smul deg hT hbal)
  rw [flowChain, boundary_family]
  simp only [flat_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3), flat_of_ge (by norm_num : (2 / 3 : ℝ) ≤ 1)]
  have e : ∀ i, Q.curve i 0 = Q.position (flowEnd hT i 0) ∧
      Q.curve i 1 = Q.position (flowEnd hT i 1) := fun i =>
    ⟨by simpa using curve_end hT hQ hA i 0, by simpa using curve_end hT hQ hA i 1⟩
  simp only [Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_smul, Finsupp.mapDomain_sub,
    Finsupp.mapDomain_single, Finsupp.mapDomain_zero] at h
  simp only [fun i => (e i).1, fun i => (e i).2]
  exact h

end Placement

/-- A family over the unit interval of placements of one graph. -/
structure PlacedFamily (T : Tangle κ Coupon) where
  /-- The placement at a parameter. -/
  at' : ℝ → Placement T
  smooth_core : ∀ e, ContDiffOn ℝ 1 (uncurry fun σ => (at' σ).core e) (univ ×ˢ Icc (0 : ℝ) 1)
  continuous_frame : ∀ e,
    ContinuousOn (uncurry fun σ => (at' σ).frame e) (univ ×ˢ Icc (0 : ℝ) 1)
  smooth_square : ∀ c,
    ContDiffOn ℝ 1 (uncurry fun σ => (at' σ).square c) (univ ×ˢ Icc (0 : ℝ × ℝ) 1)
  embedded : ∀ σ ∈ Icc (0 : ℝ) 1, (at' σ).IsEmbedded
  attached : ∀ σ ∈ Icc (0 : ℝ) 1, (at' σ).IsAttached

namespace PlacedFamily

variable (F : PlacedFamily T)

lemma uniqueDiffOn_strip : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1) :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Icc zero_lt_one)

lemma uniqueDiffOn_square : UniqueDiffOn ℝ (Icc (0 : ℝ × ℝ) 1) := by
  rw [Icc_prod_eq]
  exact (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)

lemma coreVelocity_eq (e : T.Strand) (σ : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (F.at' σ).coreVelocity e t = fderivWithin ℝ (uncurry fun σ => (F.at' σ).core e)
      (univ ×ˢ Icc (0 : ℝ) 1) (σ, t) (0, 1) := by
  have h := (((F.smooth_core e).differentiableOn one_ne_zero (σ, t) ⟨trivial, ht⟩).hasFDerivWithinAt
    ).comp_hasDerivWithinAt t
    (((hasDerivAt_const t σ).prodMk (hasDerivAt_id t)).hasDerivWithinAt (s := Icc (0 : ℝ) 1))
    (fun u hu => ⟨trivial, hu⟩)
  exact h.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)

lemma squareDeriv_eq (c : Fin T.numCoupons) (σ : ℝ) {q : ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ × ℝ) 1) (w : ℝ × ℝ) :
    (F.at' σ).squareDeriv c q w = fderivWithin ℝ (uncurry fun σ => (F.at' σ).square c)
      (univ ×ˢ Icc (0 : ℝ × ℝ) 1) (σ, q) (0, w) := by
  have h := (((F.smooth_square c).differentiableOn one_ne_zero (σ, q)
    ⟨trivial, hq⟩).hasFDerivWithinAt).comp (f := fun u : ℝ × ℝ => (σ, u)) q
    ((hasFDerivAt_const σ q).prodMk (hasFDerivAt_id q)).hasFDerivWithinAt
    (show MapsTo (fun u : ℝ × ℝ => (σ, u)) (Icc 0 1) (univ ×ˢ Icc (0 : ℝ × ℝ) 1) from
      fun u hu => ⟨trivial, hu⟩)
  have he := h.fderivWithin (uniqueDiffOn_square q hq)
  exact DFunLike.congr_fun he w

lemma continuousOn_core_velocity (e : T.Strand) :
    ContinuousOn (fun z : ℝ × ℝ => (F.at' z.1).coreVelocity e z.2) (univ ×ˢ Icc (0 : ℝ) 1) :=
  (((F.smooth_core e).continuousOn_fderivWithin uniqueDiffOn_strip le_rfl).clm_apply
    continuousOn_const).congr fun z hz => F.coreVelocity_eq e z.1 hz.2

lemma continuousOn_squareDeriv (c : Fin T.numCoupons) (w : ℝ × ℝ) :
    ContinuousOn (fun z : ℝ × (ℝ × ℝ) => (F.at' z.1).squareDeriv c z.2 w)
      (univ ×ˢ Icc (0 : ℝ × ℝ) 1) :=
  (((F.smooth_square c).continuousOn_fderivWithin (uniqueDiffOn_univ.prod uniqueDiffOn_square)
    le_rfl).clm_apply continuousOn_const).congr fun z hz => F.squareDeriv_eq c z.1 hz.2 w

lemma continuousOn_triple {X : Type*} [TopologicalSpace X] {s : Set X} {f g h : X → V}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) (hh : ContinuousOn h s) :
    ContinuousOn (fun x => triple (f x) (g x) (h x)) s := by
  simp only [triple_def]
  have hc : ∀ {f : X → V}, ContinuousOn f s → ∀ i, ContinuousOn (fun x => f x i) s :=
    fun hf i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hf
  exact ((((hc hf 0).mul (((hc hg 1).mul (hc hh 2)).sub ((hc hg 2).mul (hc hh 1)))).sub
    ((hc hf 1).mul (((hc hg 0).mul (hc hh 2)).sub ((hc hg 2).mul (hc hh 0))))).add
    ((hc hf 2).mul (((hc hg 0).mul (hc hh 1)).sub ((hc hg 1).mul (hc hh 0)))))

/-- At every point some vector is positive for all ribbons and squares through it. -/
lemma exists_positive_vector (σ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) 1) (hT : T.numEnds = 0) (x : V) :
    ∃ d : V, (∀ e, ∀ t ∈ Icc (0 : ℝ) 1, (F.at' σ).core e t = x →
        0 < triple ((F.at' σ).coreVelocity e t) ((F.at' σ).frame e t) d) ∧
      ∀ c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, (F.at' σ).square c q = x →
        0 < triple ((F.at' σ).squareDeriv c q (1, 0)) ((F.at' σ).squareDeriv c q (0, 1)) d := by
  set Q := F.at' σ
  have hQ := F.embedded σ hσ
  by_cases hsq : ∃ c, ∃ q ∈ Icc (0 : ℝ × ℝ) 1, Q.square c q = x
  · obtain ⟨c, q, hq, rfl⟩ := hsq
    have hli : LinearIndependent ℝ ![Q.squareDeriv c q (1, 0), Q.squareDeriv c q (0, 1)] := by
      rw [LinearIndependent.pair_iff]
      intro s t e
      rw [← map_smul, ← map_smul, ← map_add] at e
      have := hQ.injective_squareDeriv c q hq (e.trans (map_zero _).symm)
      simpa [Prod.ext_iff] using this
    obtain ⟨d, hd⟩ := exists_triple_pos hli
    refine ⟨d, fun e t ht het => ?_, fun c' q' hq' he' => ?_⟩
    · obtain ⟨k, rfl, hk⟩ := hQ.core_eq_square e t ht c q hq het
      obtain ⟨b, rfl⟩ : ∃ b : Fin 2, t = ((b : ℕ) : ℝ) := by
        rcases hk with rfl | rfl
        exacts [⟨0, by simp⟩, ⟨1, by simp⟩]
      obtain ⟨-, -, hpos, a, r, -, har, hv, hf⟩ := F.attached σ hσ k b _ (endpoint_eq hT k b)
      generalize portAt hT k b = y at hpos hv hf
      obtain ⟨c', p⟩ := y
      have hp := hQ.injOn_square (x₁ := (c', (T.label c').portPoint p)) (x₂ := (c, q))
        (portPoint_mem _ _) hq (hpos.symm.trans het)
      simp only [Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      rw [hv, hf, triple_smul_left, triple_swap]
      nlinarith
    · have hp := hQ.injOn_square (x₁ := (c', q')) (x₂ := (c, q)) hq' hq he'
      simp only [Prod.mk.injEq] at hp
      rwa [hp.1, hp.2]
  push Not at hsq
  by_cases hc : ∃ e, ∃ t ∈ Icc (0 : ℝ) 1, Q.core e t = x
  swap
  · push Not at hc
    exact ⟨0, fun e t ht h => absurd h (hc e t ht), fun c q hq h => absurd h (hsq c q hq)⟩
  obtain ⟨e, t, ht, rfl⟩ := hc
  obtain ⟨d, hd⟩ := exists_triple_pos (hQ.independent e t ht)
  refine ⟨d, fun e' t' ht' h => ?_, fun c q hq h => absurd h (hsq c q hq)⟩
  obtain ⟨rfl, rfl | ⟨l, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩ := hQ.core_eq e' e t' ht' t ht h
  · exact hd
  all_goals rwa [(hQ.periodic l).2.1, (hQ.periodic l).2.2] at *

/-- A smooth field along the family points to the positive side everywhere. -/
theorem exists_positiveField (hT : T.numEnds = 0) :
    ∃ N : ℝ → V → V, ContDiff ℝ ∞ (uncurry N) ∧
      ∀ σ ∈ Icc (0 : ℝ) 1, (F.at' σ).IsPositiveField (N σ) := by
  let good : ℝ × V → Set V := fun x => {d | x.1 ∈ Icc (0 : ℝ) 1 →
    (∀ e, ∀ t ∈ Icc (0 : ℝ) 1, (F.at' x.1).core e t = x.2 →
      0 < triple ((F.at' x.1).coreVelocity e t) ((F.at' x.1).frame e t) d) ∧
    ∀ c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, (F.at' x.1).square c q = x.2 →
      0 < triple ((F.at' x.1).squareDeriv c q (1, 0)) ((F.at' x.1).squareDeriv c q (0, 1)) d}
  have htr : ∀ a b x y : V, ∀ r r' : ℝ, triple a b (r • x + r' • y) =
      r * triple a b x + r' * triple a b y := fun a b x y r r' => by simp [triple_def]; ring
  have hconv : ∀ x, Convex ℝ (good x) := fun x d hd d' hd' r r' hr hr' hrr hx => by
    refine ⟨fun e t ht he => ?_, fun c q hq he => ?_⟩ <;> rw [htr]
    · have h1 := (hd hx).1 e t ht he
      have h2 := (hd' hx).1 e t ht he
      rcases hr.eq_or_lt with rfl | hr0
      · obtain rfl : r' = 1 := by linarith
        linarith
      · nlinarith [mul_pos hr0 h1, mul_nonneg hr' h2.le]
    · have h1 := (hd hx).2 c q hq he
      have h2 := (hd' hx).2 c q hq he
      rcases hr.eq_or_lt with rfl | hr0
      · obtain rfl : r' = 1 := by linarith
        linarith
      · nlinarith [mul_pos hr0 h1, mul_nonneg hr' h2.le]
  have hloc : ∀ x : ℝ × V, ∃ d : V, ∀ᶠ y in 𝓝 x, d ∈ good y := by
    intro x
    by_cases hx : x.1 ∈ Icc (0 : ℝ) 1
    swap
    · refine ⟨0, ?_⟩
      filter_upwards
          [(isClosed_Icc.preimage (continuous_fst (X := ℝ) (Y := V))).isOpen_compl.mem_nhds
        (x := x) hx] with y hy h using absurd h hy
    obtain ⟨d, hd, hd'⟩ := F.exists_positive_vector x.1 hx hT x.2
    have h1 : ∀ e, ∀ᶠ y in 𝓝 x, y.1 ∈ Icc (0 : ℝ) 1 → ∀ t ∈ Icc (0 : ℝ) 1,
        (F.at' y.1).core e t = y.2 →
          0 < triple ((F.at' y.1).coreVelocity e t) ((F.at' y.1).frame e t) d := fun e => by
      let S := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
      have hS : S ⊆ univ ×ˢ Icc (0 : ℝ) 1 := prod_mono (subset_univ _) subset_rfl
      have hbad : IsCompact (S ∩ (fun z => triple ((F.at' z.1).coreVelocity e z.2)
          ((F.at' z.1).frame e z.2) d) ⁻¹' Iic 0) :=
        (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
          ((continuousOn_triple ((F.continuousOn_core_velocity e).mono hS)
            ((F.continuous_frame e).mono hS) continuousOn_const).preimage_isClosed_of_isClosed
              (isClosed_Icc.prod isClosed_Icc) isClosed_Iic) inter_subset_left
      have him := hbad.image_of_continuousOn (f := fun z => (z.1, (F.at' z.1).core e z.2))
        ((continuousOn_fst.prodMk ((F.smooth_core e).continuousOn)).mono
          (inter_subset_left.trans hS))
      filter_upwards [him.isClosed.isOpen_compl.mem_nhds (x := x) (by
        rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
        exact absurd (hd e z.2 hz.2 rfl) (not_lt.2 hz'))] with y hy hy1 t ht he
      exact not_le.1 fun hle => hy ⟨(y.1, t), ⟨⟨hy1, ht⟩, hle⟩, Prod.ext rfl he⟩
    have h2 : ∀ c, ∀ᶠ y in 𝓝 x, y.1 ∈ Icc (0 : ℝ) 1 → ∀ q ∈ Icc (0 : ℝ × ℝ) 1,
        (F.at' y.1).square c q = y.2 → 0 < triple ((F.at' y.1).squareDeriv c q (1, 0))
          ((F.at' y.1).squareDeriv c q (0, 1)) d := fun c => by
      let S := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ × ℝ) 1
      have hS : S ⊆ univ ×ˢ Icc (0 : ℝ × ℝ) 1 := prod_mono (subset_univ _) subset_rfl
      have hbad : IsCompact (S ∩ (fun z => triple ((F.at' z.1).squareDeriv c z.2 (1, 0))
          ((F.at' z.1).squareDeriv c z.2 (0, 1)) d) ⁻¹' Iic 0) :=
        (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
          ((continuousOn_triple ((F.continuousOn_squareDeriv c _).mono hS)
            ((F.continuousOn_squareDeriv c _).mono hS)
            continuousOn_const).preimage_isClosed_of_isClosed
              (isClosed_Icc.prod isClosed_Icc) isClosed_Iic) inter_subset_left
      have him := hbad.image_of_continuousOn (f := fun z => (z.1, (F.at' z.1).square c z.2))
        ((continuousOn_fst.prodMk ((F.smooth_square c).continuousOn)).mono
          (inter_subset_left.trans hS))
      filter_upwards [him.isClosed.isOpen_compl.mem_nhds (x := x) (by
        rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
        exact absurd (hd' c z.2 hz.2 rfl) (not_lt.2 hz'))] with y hy hy1 q hq he
      exact not_le.1 fun hle => hy ⟨(y.1, q), ⟨⟨hy1, hq⟩, hle⟩, Prod.ext rfl he⟩
    exact ⟨d, (eventually_all.2 h1).and (eventually_all.2 h2) |>.mono fun y hy hy1 =>
      ⟨fun e => hy.1 e hy1, fun c => hy.2 c hy1⟩⟩
  obtain ⟨g, hg⟩ :=
    exists_contMDiffMap_forall_mem_convex_of_local_const (n := ⊤) 𝓘(ℝ, ℝ × V) hconv hloc
  refine ⟨fun σ p => g (σ, p), contMDiff_iff_contDiff.1 g.contMDiff, fun σ hσ => ⟨?_, ?_⟩⟩
  · exact fun e t ht => (hg (σ, (F.at' σ).core e t) hσ).1 e t ht rfl
  · exact fun c q hq => (hg (σ, (F.at' σ).square c q) hσ).2 c q hq rfl

/-- The curves of the flow along the family, pushed by deformations to the positive sides. -/
def pushFamily (hT : T.numEnds = 0)
    (push : ℝ → ℝ → V → V) (hpush : ContDiff ℝ 1 fun z : ℝ × ℝ × V => push z.1 z.2.1 z.2.2)
    (hzero : ∀ σ x, push σ 0 x = x)
    (hpos : ∀ σ ∈ Icc (0 : ℝ) 1,
      (F.at' σ).IsPositiveField fun x => deriv (fun η => push σ η x) 0) :
    PushFamily (FlowPiece T) where
  curve i σ := (F.at' σ).curve i
  velocity i σ := (F.at' σ).velocity i
  push := push
  continuousOn_curve := by
    rintro (e | x)
    · exact ((F.smooth_core e).continuousOn).mono (prod_mono (subset_univ _) subset_rfl)
    · exact (F.smooth_square x.1).continuousOn.comp (f := fun z : ℝ × ℝ =>
        (z.1, spoke ((T.label x.1).portPoint x.2) z.2)) (by unfold spoke; fun_prop)
        fun z hz => ⟨trivial, spoke_mem _ (portPoint_mem _ _) hz.2⟩
  continuousOn_velocity := by
    rintro (e | x)
    · exact (F.continuousOn_core_velocity e).mono (prod_mono (subset_univ _) subset_rfl)
    · exact (F.continuousOn_squareDeriv x.1 _).comp (f := fun z : ℝ × ℝ =>
        (z.1, spoke ((T.label x.1).portPoint x.2) z.2)) (by unfold spoke; fun_prop)
        fun z hz => ⟨trivial, spoke_mem _ (portPoint_mem _ _) hz.2⟩
  hasDerivWithinAt_curve := by
    rintro (e | x) σ hσ s hs
    · exact ((F.embedded σ hσ).smooth_core e).differentiableOn one_ne_zero s hs |>.hasDerivWithinAt
    · have hq := spoke_mem _ (portPoint_mem (T.label x.1) x.2) hs
      have hd : HasDerivWithinAt (spoke ((T.label x.1).portPoint x.2))
          ((T.label x.1).portPoint x.2 - middlePoint) (Icc 0 1) s :=
        ((((hasDerivAt_id s).smul_const _).congr_deriv (one_smul ℝ _)).const_add
          middlePoint).hasDerivWithinAt
      exact ((((F.embedded σ hσ).smooth_square x.1).differentiableOn one_ne_zero _
        hq).hasFDerivWithinAt.comp_hasDerivWithinAt s hd
        fun u hu => spoke_mem _ (portPoint_mem _ _) hu)
  contDiff_push := hpush
  push_zero := hzero
  transverse := by
    rintro (e | x) σ hσ s hs a ε h
    · exact Placement.core_transverse (F.embedded σ hσ) (hpos σ hσ) hs h
    · have hw : (F.at' σ).squareDeriv x.1 (spoke ((T.label x.1).portPoint x.2) s)
          (a • ((T.label x.1).portPoint x.2 - middlePoint)) +
          ε • (fun y => deriv (fun η => push σ η y) 0)
            ((F.at' σ).square x.1 (spoke ((T.label x.1).portPoint x.2) s)) = 0 := by
        rw [map_smul]
        exact h
      obtain ⟨h1, h2⟩ := Placement.square_transverse (F.embedded σ hσ) (hpos σ hσ)
        (spoke_mem _ (portPoint_mem _ _) hs) hw
      refine ⟨(smul_eq_zero.1 h1).resolve_right fun h0 => ?_, h2⟩
      have h3 := congrArg Prod.snd h0
      rcases hl : x.2 with l | l <;> norm_num [CouponLabel.portPoint, middlePoint, hl] at h3
  pattern := by
    intro i j σ hσ s hs t ht h
    rcases Placement.curve_eq_cases hT (F.embedded σ hσ) (F.attached σ hσ) hs ht h with
      hd | ⟨b, b', rfl, rfl, hnode⟩
    · exact .inl hd
    by_cases hne : (i, b) = (j, b')
    · simp only [Prod.mk.injEq] at hne
      exact .inl ⟨hne.1, by rw [hne.2]⟩
    refine .inr ⟨?_, fun a a' ε hε h0 h1 h0' h1' hz => ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with σ' hσ'
      rw [Placement.curve_end hT (F.embedded σ' hσ') (F.attached σ' hσ'),
        Placement.curve_end hT (F.embedded σ' hσ') (F.attached σ' hσ'), hnode]
    · exact Placement.ends_apart hT (F.embedded σ hσ) (F.attached σ hσ) (hpos σ hσ) hne hnode a a' ε
        (fun e => h0 (by simp [e])) (fun e => h1 (by simp [e])) (fun e => h0' (by simp [e]))
        (fun e => h1' (by simp [e])) hz

/-- Along a family of placements and of positive pushes, the pairing of the pushed flow with the
flow is eventually one number. -/
theorem exists_eventually_eq (hT : T.numEnds = 0) (deg : κ → ℤ) (hbal : IsBalanced T deg)
    (push : ℝ → ℝ → V → V) (hpush : ContDiff ℝ 1 fun z : ℝ × ℝ × V => push z.1 z.2.1 z.2.2)
    (hzero : ∀ σ x, push σ 0 x = x)
    (hpos : ∀ σ ∈ Icc (0 : ℝ) 1,
      (F.at' σ).IsPositiveField fun x => deriv (fun η => push σ η x) 0) :
    ∃ l : ℝ, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      pairing (mapChain (push σ ε) ((F.at' σ).flowChain deg)) ((F.at' σ).flowChain deg) = l := by
  obtain ⟨ε₀, hε₀, heq⟩ := (F.pushFamily hT push hpush hzero hpos).exists_pairing_eq
      (flowWeight T deg) fun σ hσ =>
    Placement.boundary_flowChain hT (F.embedded σ hσ) (F.attached σ hσ) deg hbal
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  refine ⟨pairing (mapChain (push 0 ε₀) ((F.at' 0).flowChain deg)) ((F.at' 0).flowChain deg),
    fun σ hσ => ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε
  have := heq σ hσ 0 h0 ε hε ε₀ ⟨hε₀, le_rfl⟩
  simp only [Placement.flowChain, mapChain_family]
  exact this

end PlacedFamily

end Canon.Skein.RibbonLinking
