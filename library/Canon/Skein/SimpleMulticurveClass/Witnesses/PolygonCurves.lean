import Canon.Lemmas.Skein.CrossArcs
import Canon.Lemmas.Skein.PlaneMarkedCurves
import Canon.Lemmas.Skein.PolygonArcs
import Canon.Skein.SimpleMulticurveClass.Witnesses.DiscCurves

/-!
# The sides and the diagonals of a polygon as curves of the disc

The `n`-th roots of unity are the vertices of a polygon in the closed unit disc. Its sides, the
arcs of the boundary circle between neighbouring vertices, and its diagonals from the vertex `1`
are curves of the disc which meet at vertices only, and leave them along different rays. A
diameter of the circle and a round circle are curves of the disc as well.
-/

noncomputable section

open Set Manifold
open scoped Manifold ContDiff Real

namespace Skein.PolygonArcs

open HomotopicMulticurves TransverseFamily DiscCurves

attribute [local instance] DiscCurves.fact_finrank

variable {B : Set (ClosedBall 2)}

/-- A smooth path which stays in the disc, has nowhere vanishing velocity and meets the marked
points at its two ends only is followed by an arc. -/
theorem exists_arc {γ : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ) (hd : ∀ t ∈ Icc (0 : ℝ) 1, deriv γ t ≠ 0)
    (hI : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ 1)
    (hB : ∀ t ∈ Icc (0 : ℝ) 1, point (γ t) ∈ B ↔ t = 0 ∨ t = 1) :
    ∃ c : MarkedCurve (𝓡∂ 2) (ClosedBall 2) B, c.loop = false ∧
      ∀ t ∈ Icc (0 : ℝ) 1, coord (c.toFun t) = γ t := by
  have h : IsDiscPath B false γ :=
    { periodic := fun h => (Bool.false_ne_true h).elim
      contDiffOn := hγ.contDiffOn
      derivWithin_ne_zero := fun t ht => by
        rw [(hγ.differentiable (by simp) t).derivWithin (uniqueDiffOn_domain false t ht)]
        exact hd t ht
      norm_le := hI
      mem_marked := fun _ => ⟨(hB 0 (left_mem_Icc.2 zero_le_one)).2 (Or.inl rfl),
        (hB 1 (right_mem_Icc.2 zero_le_one)).2 (Or.inr rfl)⟩
      notMem_marked := fun t ht h => by
        have ht' := ht.resolve_left Bool.false_ne_true
        rcases (hB t (Ioo_subset_Icc_self ht')).1 h with rfl | rfl
        exacts [lt_irrefl _ ht'.1, lt_irrefl _ ht'.2] }
  exact ⟨curve h, rfl, fun t ht => coord_curve h ht⟩

/-- Two arcs of the disc which leave a common point along one ray do so in the complex
coordinate. -/
theorem sameRay_leave {c d : MarkedCurve (𝓡∂ 2) (ClosedBall 2) B}
    {γ δ : ℝ → ℂ} (hcl : c.loop = false) (hdl : d.loop = false)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, coord (c.toFun t) = γ t)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, coord (d.toFun t) = δ t) (hγ : Differentiable ℝ γ)
    (hδ : Differentiable ℝ δ) {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (e : c.toFun t = d.toFun u) (h : SameRay ℝ (c.outward t) (d.outward u)) :
    SameRay ℝ (leave γ t) (leave δ u) := by
  have hcd : MarkedCurve.domain c.loop = Icc 0 1 := by rw [hcl]; rfl
  have hdd : MarkedCurve.domain d.loop = Icc 0 1 := by rw [hdl]; rfl
  have h1 := mfderiv_outward contMDiff_coord (hcd ▸ hc) (hcd ▸ ht)
    (hγ t).hasDerivAt.hasDerivWithinAt
  have h2 := mfderiv_outward contMDiff_coord (hdd ▸ hd) (hdd ▸ hu)
    (hδ u).hasDerivAt.hasDerivWithinAt
  rw [← e] at h2
  rw [leave, leave, ← h1, ← h2]
  exact h.map (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) coord (c.toFun t)).toLinearMap

/-- The vertices of the polygon with `n` vertices in the closed unit disc: the points whose
complex coordinate is an `n`-th root of unity. -/
def vertices (n : ℕ) : Set (ClosedBall 2) := {p | coord p ^ n = 1}

theorem point_mem_vertices_iff {n : ℕ} {z : ℂ} (hz : ‖z‖ ≤ 1) :
    point z ∈ vertices n ↔ z ^ n = 1 := by
  rw [vertices, mem_ofPred_eq, coord_point hz]

theorem finite_vertices {n : ℕ} (hn : n ≠ 0) : (vertices n).Finite :=
  ((Polynomial.nthRootsFinset n (1 : ℂ)).finite_toSet.preimage coord_injective.injOn).subset
    fun _ hp => (Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hn) _).2 hp

theorem norm_coord_of_mem_vertices {n : ℕ} (hn : n ≠ 0) {p : ClosedBall 2} (hp : p ∈ vertices n) :
    ‖coord p‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one hp hn

/-- The number of the vertex at which the side number `k` ends. -/
def nextVertex (n k : ℕ) : ℕ := if k + 1 = n then 0 else k + 1

theorem sidePath_one {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    sidePath n k 1 = sidePath n (nextVertex n k) 0 := by
  rw [sidePath_eq_iff hn, nextVertex]
  split_ifs with h
  · exact ⟨1, by rw [← h]; push_cast; ring⟩
  · exact ⟨0, by push_cast; ring⟩

theorem sidePath_zero_inj {n k l : ℕ} (hk : k < n) (hl : l < n)
    (h : sidePath n k 0 = sidePath n l 0) : k = l := by
  by_contra hkl
  exact sidePath_zero_ne hk hl hkl h

/-- The sides and the diagonals of a polygon are curves of the disc which do not meet themselves.
Two of them meet at vertices only, which they leave along different rays, and when there are three
vertices or more they do not have the same ends. -/
theorem exists_sides_diagonals {n : ℕ} (hn : 2 ≤ n) :
    ∃ c : Fin n ⊕ Fin (n - 3) → MarkedCurve (𝓡∂ 2) (ClosedBall 2) (vertices n),
      (∀ i, (c i).loop = false) ∧
      (∀ k, ∀ t ∈ Icc (0 : ℝ) 1, coord ((c (Sum.inl k)).toFun t) = sidePath n k t) ∧
      (∀ k, ∀ t ∈ Icc (0 : ℝ) 1, coord ((c (Sum.inr k)).toFun t) = diagonalPath n (k + 2) t) ∧
      (∀ i, InjOn (c i).toFun (Icc 0 1)) ∧
      (3 ≤ n → ∀ i j, ({(c i).toFun 0, (c i).toFun 1} : Set (ClosedBall 2)) =
        {(c j).toFun 0, (c j).toFun 1} → i = j) ∧
      ∀ i j, i ≠ j → ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, (c i).toFun t = (c j).toFun u →
        (c i).toFun t ∈ vertices n ∧ ¬SameRay ℝ ((c i).outward t) ((c j).outward u) := by
  have hn0 : n ≠ 0 := by omega
  have hlt : ∀ k : Fin (n - 3), (k : ℕ) + 2 < n := fun k => by omega
  have h2 : ∀ k : Fin (n - 3), (k : ℕ) + 2 ≠ 0 := fun k => by omega
  have hside : ∀ k : Fin n, ∃ c : MarkedCurve (𝓡∂ 2) (ClosedBall 2) (vertices n), c.loop = false ∧
      ∀ t ∈ Icc (0 : ℝ) 1, coord (c.toFun t) = sidePath n k t := fun k =>
    exists_arc (contDiff_sidePath n k) (fun t _ => deriv_sidePath_ne_zero hn0 k t)
      (fun t _ => (norm_sidePath n k t).le) fun t ht => by
        rw [← sidePath_pow_eq_one_iff hn0 k ht, point_mem_vertices_iff (norm_sidePath n k t).le]
  have hdiag : ∀ k : Fin (n - 3), ∃ c : MarkedCurve (𝓡∂ 2) (ClosedBall 2) (vertices n),
      c.loop = false ∧ ∀ t ∈ Icc (0 : ℝ) 1, coord (c.toFun t) = diagonalPath n (k + 2) t :=
    fun k => exists_arc (contDiff_diagonalPath n _)
      (fun t _ => by
        rw [deriv_diagonalPath]
        exact sub_ne_zero.2 (sidePath_zero_ne_one (hlt k) (h2 k)))
      (fun t ht => norm_diagonalPath_le (hlt k) (h2 k) ht) fun t ht => by
        rw [← diagonalPath_pow_eq_one_iff (hlt k) (h2 k) ht,
          point_mem_vertices_iff (norm_diagonalPath_le (hlt k) (h2 k) ht)]
  choose a hal ha using hside
  choose b hbl hb using hdiag
  have hmark : ∀ {c : MarkedCurve (𝓡∂ 2) (ClosedBall 2) (vertices n)} {t : ℝ}, c.loop = false →
      t = 0 ∨ t = 1 → c.toFun t ∈ vertices n := fun {c} {t} hc ht => by
    rcases ht with rfl | rfl
    exacts [(c.2.2.2.2.2.1 hc).1, (c.2.2.2.2.2.1 hc).2]
  have hda : ∀ k : Fin n, Differentiable ℝ (sidePath n k) := fun k =>
    (contDiff_sidePath n k).differentiable (by simp)
  have hdb : ∀ k : Fin (n - 3), Differentiable ℝ (diagonalPath n (k + 2)) := fun k =>
    (contDiff_diagonalPath n _).differentiable (by simp)
  -- a diagonal and a side
  have hba : ∀ k l, ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, (b k).toFun t = (a l).toFun u →
      (b k).toFun t ∈ vertices n ∧ ¬SameRay ℝ ((b k).outward t) ((a l).outward u) := by
    intro k l t ht u hu e
    have h := not_sameRay_diagonalPath_sidePath (l := l) (u := u) (hlt k) (h2 k) ht
      (by rw [← hb k t ht, ← ha l u hu, e])
    exact ⟨hmark (hbl k) h.1, fun hs => h.2 (sameRay_leave (hbl k) (hal l) (hb k) (ha l) (hdb k)
      (hda l) ht hu e hs)⟩
  refine ⟨Sum.elim a b, ?_, ha, hb, ?_, fun hn3 => ?_, ?_⟩
  · rintro (k | k)
    exacts [hal k, hbl k]
  · rintro (k | k) t ht u hu e
    · exact injOn_sidePath hn k ht hu (by rw [← ha k t ht, ← ha k u hu]; exact congrArg coord e)
    · exact diagonalPath_injective (hlt k) (h2 k)
        (by rw [← hb k t ht, ← hb k u hu]; exact congrArg coord e)
  · have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    -- the ends are the vertices with the following numbers
    let v : Fin n ⊕ Fin (n - 3) → ℕ × ℕ :=
      Sum.elim (fun k => (k, nextVertex n k)) fun k => (0, k + 2)
    have hv : ∀ i, (v i).1 < n ∧ (v i).2 < n := by
      rintro (k | k)
      · refine ⟨k.2, ?_⟩
        show nextVertex n k < n
        rw [nextVertex]
        split_ifs <;> omega
      · exact ⟨Nat.pos_of_ne_zero hn0, hlt k⟩
    have hend : ∀ i, coord ((Sum.elim a b i).toFun 0) = sidePath n (v i).1 0 ∧
        coord ((Sum.elim a b i).toFun 1) = sidePath n (v i).2 0 := by
      rintro (k | k)
      · exact ⟨ha k 0 h0, (ha k 1 h1).trans (sidePath_one hn0 k)⟩
      · exact ⟨(hb k 0 h0).trans ((diagonalPath_zero n _).trans (sidePath_zero_zero n).symm),
          (hb k 1 h1).trans (diagonalPath_one n _)⟩
    intro i j hij
    have hij' : (v i).1 = (v j).1 ∧ (v i).2 = (v j).2 ∨ (v i).1 = (v j).2 ∧ (v i).2 = (v j).1 := by
      refine (Set.pair_eq_pair_iff.1 hij).imp (fun h => ?_) fun h => ?_
      · exact ⟨sidePath_zero_inj (hv i).1 (hv j).1 (by rw [← (hend i).1, ← (hend j).1, h.1]),
          sidePath_zero_inj (hv i).2 (hv j).2 (by rw [← (hend i).2, ← (hend j).2, h.2])⟩
      · exact ⟨sidePath_zero_inj (hv i).1 (hv j).2 (by rw [← (hend i).1, ← (hend j).2, h.1]),
          sidePath_zero_inj (hv i).2 (hv j).1 (by rw [← (hend i).2, ← (hend j).1, h.2])⟩
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [v, Sum.elim_inl, Sum.elim_inr, nextVertex] at hij'
    · refine congrArg Sum.inl (Fin.ext ?_)
      split_ifs at hij' <;> omega
    · have hj := j.2
      split_ifs at hij' <;> rcases hij' with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> first | omega | exact e2.elim
    · have hi := i.2
      split_ifs at hij' <;> rcases hij' with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> first | omega | exact e1.elim
    · exact congrArg Sum.inr (Fin.ext (by omega))
  · rintro (k | k) (l | l) hkl t ht u hu e
    · have hkl' : (k : ℕ) ≠ l := fun h => hkl (congrArg Sum.inl (Fin.ext h))
      have e' : sidePath n k t = sidePath n l u := by
        rw [← ha k t ht, ← ha l u hu]
        exact congrArg coord e
      have hends := ends_of_sidePath_eq k.2 l.2 hkl' ht hu e'
      exact ⟨hmark (hal k) (hends.imp And.left And.left), fun hs =>
        not_sameRay_sidePath k.2 l.2 hkl' ht hu e' (sameRay_leave (hal k) (hal l) (ha k) (ha l)
          (hda k) (hda l) ht hu e hs)⟩
    · have h := hba l k u hu t ht e.symm
      exact ⟨e ▸ h.1, fun hs => h.2 hs.symm⟩
    · exact hba k l t ht u hu e
    · have h := not_sameRay_diagonalPath (hlt k) (hlt l) (h2 k) (h2 l)
        (fun h => hkl (congrArg Sum.inr (Fin.ext (by omega)))) ht hu (by
          rw [← hb k t ht, ← hb l u hu]
          exact congrArg coord e)
      exact ⟨hmark (hbl k) (Or.inl h.1), fun hs => h.2 (sameRay_leave (hbl k) (hbl l) (hb k)
        (hb l) (hdb k) (hdb l) ht hu e hs)⟩

theorem hasDerivAt_diameter (a : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => a * (1 - 2 * t)) (a * -2) t := by
  simpa using (((hasDerivAt_id t).ofReal_comp.const_mul 2).const_sub 1).const_mul a

/-- The diagonal of the square from the vertex `a` to the vertex `-a`. -/
theorem exists_diameter {a : ℂ} (ha : a ^ 4 = 1) :
    ∃ c : MarkedCurve (𝓡∂ 2) (ClosedBall 2) (vertices 4), c.loop = false ∧
      ∀ t ∈ Icc (0 : ℝ) 1, coord (c.toFun t) = a * (1 - 2 * t) := by
  have ha1 : ‖a‖ = 1 := Complex.norm_eq_one_of_pow_eq_one ha four_ne_zero
  have hnorm : ∀ t ∈ Icc (0 : ℝ) 1, ‖a * (1 - 2 * t)‖ ≤ 1 := fun t ht => by
    rw [norm_mul, ha1, one_mul, show (1 - 2 * t : ℂ) = ((1 - 2 * t : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine exists_arc (contDiff_const.mul (contDiff_const.sub
    (contDiff_const.mul Complex.ofRealCLM.contDiff))) (fun t _ => ?_) hnorm fun t ht => ?_
  · rw [(hasDerivAt_diameter a t).deriv]
    exact mul_ne_zero (norm_ne_zero_iff.1 (ha1 ▸ one_ne_zero)) (by norm_num)
  · rw [point_mem_vertices_iff (hnorm t ht), mul_pow, ha, one_mul]
    constructor
    · intro h
      have h' : (1 - 2 * t) ^ 4 = 1 := by exact_mod_cast h
      have h2 : t * (1 - t) * ((1 - 2 * t) ^ 2 + 1) = 0 := by linear_combination (-1 / 4) * h'
      rcases mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right (by positivity)) with h3 | h3
      exacts [Or.inl h3, Or.inr (by linarith)]
    · rintro (rfl | rfl) <;> norm_num

open Classical in
/-- The two diagonals of the square form a transverse multicurve, and they cross at the centre
of the disc. -/
theorem exists_diagonals_square :
    ∃ c d : MarkedCurve (𝓡∂ 2) (ClosedBall 2) (vertices 4),
      (c.loop = false ∧ d.loop = false) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, coord (c.toFun t) = 1 - 2 * t ∧
        coord (d.toFun t) = Complex.I * (1 - 2 * t)) ∧
      IsTransverseMulticurve {c, d} := by
  obtain ⟨c, hcl, hc⟩ := exists_diameter (a := 1) (one_pow 4)
  obtain ⟨d, hdl, hd⟩ := exists_diameter (a := Complex.I) (by simp)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hcd : c ≠ d := fun e => by
    have e1 := hc 0 h0
    rw [e, hd 0 h0] at e1
    simpa using congrArg Complex.re e1
  have hinj : ∀ {x : MarkedCurve (𝓡∂ 2) (ClosedBall 2) (vertices 4)} {a : ℂ}, a ≠ 0 →
      (∀ t ∈ Icc (0 : ℝ) 1, coord (x.toFun t) = a * (1 - 2 * t)) → InjOn x.toFun (Icc 0 1) := by
    intro x a ha hx t ht u hu e
    have e1 := mul_left_cancel₀ ha ((hx t ht).symm.trans ((congrArg coord e).trans (hx u hu)))
    have e2 : (t : ℂ) = u := by linear_combination (-1 / 2) * e1
    exact Complex.ofReal_injective e2
  refine ⟨c, d, ⟨hcl, hdl⟩, fun t ht => ⟨by rw [hc t ht, one_mul], hd t ht⟩,
    CrossArcs.isTransverseMulticurve_pair hcl hdl hcd (hinj one_ne_zero hc)
      (hinj Complex.I_ne_zero hd) fun t ht u hu e => ?_⟩
  have e1 : (1 : ℂ) * (1 - 2 * t) = Complex.I * (1 - 2 * u) := by rw [← hc t ht, ← hd u hu, e]
  have e2 := congrArg Complex.re e1
  have e3 := congrArg Complex.im e1
  simp at e2 e3
  obtain rfl : t = 1 / 2 := by linarith
  obtain rfl : u = 1 / 2 := by linarith
  refine ⟨c.2.2.2.2.2.2 _ (Or.inr ⟨by norm_num, by norm_num⟩), fun hspan => ?_⟩
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1
    (hspan ▸ Submodule.mem_span_singleton_self (c.outward (1 / 2)))
  have hcd' : MarkedCurve.domain c.loop = Icc 0 1 := by rw [hcl]; rfl
  have hdd' : MarkedCurve.domain d.loop = Icc 0 1 := by rw [hdl]; rfl
  have k1 := mfderiv_outward contMDiff_coord (hcd' ▸ hc) (hcd' ▸ ht)
    (hasDerivAt_diameter 1 _).hasDerivWithinAt
  have k2 := mfderiv_outward contMDiff_coord (hdd' ▸ hd) (hdd' ▸ hu)
    (hasDerivAt_diameter Complex.I _).hasDerivWithinAt
  rw [← e] at k2
  rw [← ha] at k1
  have k3 := (map_smul _ a _).symm.trans k1
  rw [k2, if_neg (by norm_num), if_neg (by norm_num)] at k3
  have k4 : (a : ℂ) * (Complex.I * -2) = 1 * -2 := k3
  simpa using congrArg Complex.re k4

section Circles

open PlaneMarkedCurve

/-- A curve along the circle of radius `r` bounds the round disc of radius `r`. -/
theorem exists_roundDisc {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) {c : MarkedCurve (𝓡∂ 2) (ClosedBall 2) B}
    (h : ∀ t ∈ MarkedCurve.domain c.loop, coord (c.toFun t) = circlePath 0 r t) :
    ∃ e : Metric.closedBall (0 : ℂ) 1 → ClosedBall 2, Topology.IsEmbedding e ∧
      e '' {z | ‖(z : ℂ)‖ = 1} = range c.toFun ∧ ∀ z, coord (e z) = r * z := by
  have hcoord : Topology.IsEmbedding coord :=
    ClosedBall.planeEquiv.symm.toHomeomorph.isEmbedding.comp ClosedBall.isEmbedding_val
  have he : ∀ z : Metric.closedBall (0 : ℂ) 1, coord (point (r * z)) = r * z := fun z =>
    coord_point (by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      exact mul_le_one₀ hr.2 (norm_nonneg _) (mem_closedBall_zero_iff.1 z.2))
  have hcomp : coord ∘ (fun z : Metric.closedBall (0 : ℂ) 1 => point (r * z)) = discMap 0 r :=
    funext fun z => (he z).trans (zero_add _).symm
  have hemb := hcomp ▸ isEmbedding_discMap 0 hr.1.ne'
  refine ⟨fun z => point (r * z), .of_comp (hcoord.continuous_iff.2 hemb.continuous)
    hcoord.continuous hemb, ?_, he⟩
  refine hcoord.injective.image_injective ?_
  rw [← image_comp, hcomp, image_discMap_sphere 0 hr.1.ne']
  refine Subset.antisymm ?_ ?_
  · rw [← image_circlePath 0 hr.1.ne']
    rintro _ ⟨t, ht, rfl⟩
    have ht' : t ∈ MarkedCurve.domain c.loop := by
      cases c.loop
      exacts [ht, mem_univ t]
    exact ⟨_, mem_range_self t, h t ht'⟩
  · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    obtain ⟨u, hu, e⟩ : ∃ u ∈ MarkedCurve.domain c.loop, c.toFun t = c.toFun u := by
      cases hl : c.loop
      · exact ⟨_, (projIcc 0 1 zero_le_one t).2, c.2.2.1 hl t⟩
      · exact ⟨t, mem_univ t, rfl⟩
    rw [e, h u hu, mem_sphere_iff_norm]
    exact norm_circlePath_sub 0 r u

/-- A loop along a round circle inside the disc is an unknot, when the marked points lie on the
boundary circle. -/
theorem exists_isUnknot (hB : ∀ p ∈ B, ‖coord p‖ = 1) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∃ c : MarkedCurve (𝓡∂ 2) (ClosedBall 2) B, (∀ t, coord (c.toFun t) = circlePath 0 r t) ∧
      c.IsUnknot := by
  have hnorm : ∀ t, ‖circlePath 0 r t‖ = r := fun t => by
    rw [← sub_zero (circlePath 0 r t), norm_circlePath_sub, abs_of_pos hr.1]
  have hdisc : ∀ {p : ClosedBall 2}, ‖coord p‖ ≤ r → p ∉ B := fun hp hpB =>
    (hp.trans_lt hr.2).ne (hB _ hpB)
  have h : IsDiscPath B true (circlePath 0 r) :=
    { periodic := fun _ => periodic_circlePath 0 r
      contDiffOn := (contDiff_circlePath 0 r).contDiffOn
      derivWithin_ne_zero := fun t ht => by
        rw [((contDiff_circlePath 0 r).differentiable (by simp) t).derivWithin
          (uniqueDiffOn_domain true t ht)]
        exact deriv_circlePath_ne_zero 0 hr.1.ne' t
      norm_le := fun t _ => (hnorm t).trans_le hr.2.le
      mem_marked := fun h => Bool.noConfusion h
      notMem_marked := fun t _ => hdisc (by
        rw [coord_point ((hnorm t).trans_le hr.2.le), hnorm]) }
  have hc : ∀ t, coord ((curve h).toFun t) = circlePath 0 r t := fun t => coord_curve h (mem_univ t)
  obtain ⟨e, he1, he2, he3⟩ := exists_roundDisc ⟨hr.1, hr.2.le⟩ (c := curve h) fun t _ => hc t
  refine ⟨curve h, hc, rfl, fun t ht u hu htu => ?_, e, he1, he2, fun z => hdisc ?_⟩
  · exact injOn_circlePath 0 hr.1.ne' ht hu (by rw [← hc t, ← hc u, htu])
  · rw [he3, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    exact mul_le_of_le_one_right hr.1.le (mem_closedBall_zero_iff.1 z.2)

/-- The boundary circle of the disc with one marked point is a contractible arc. -/
theorem exists_isContractibleArc :
    ∃ c : MarkedCurve (𝓡∂ 2) (ClosedBall 2) (vertices 1),
      (∀ t ∈ Icc (0 : ℝ) 1, coord (c.toFun t) = circlePath 0 1 t) ∧ c.IsContractibleArc := by
  have hnorm : ∀ t, ‖circlePath 0 1 t‖ = 1 := fun t => by
    rw [← sub_zero (circlePath 0 1 t), norm_circlePath_sub, abs_one]
  have hB : ∀ t ∈ Icc (0 : ℝ) 1, point (circlePath 0 1 t) ∈ vertices 1 ↔ t = 0 ∨ t = 1 := by
    intro t ht
    rw [point_mem_vertices_iff (hnorm t).le, pow_one]
    refine ⟨fun h => ?_, ?_⟩
    · by_contra hne
      rw [not_or] at hne
      exact circlePath_ne_start 0 one_ne_zero ⟨ht.1.lt_of_ne (Ne.symm hne.1), ht.2.lt_of_ne hne.2⟩
        (by rw [h]; simp)
    · rintro (rfl | rfl)
      · simp [circlePath_zero]
      · simp [circlePath_one]
  obtain ⟨c, hl, hc⟩ := exists_arc (contDiff_circlePath 0 1)
    (fun t _ => deriv_circlePath_ne_zero 0 one_ne_zero t) (fun t _ => (hnorm t).le) hB
  obtain ⟨e, he1, he2, he3⟩ := exists_roundDisc (r := 1) ⟨one_pos, le_rfl⟩ (c := c)
    (by rw [hl]; exact hc)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨c, hc, hl, fun t ht u hu htu => ?_, coord_injective ?_, e, he1, he2, fun z hz =>
    coord_injective ?_⟩
  · exact injOn_circlePath 0 one_ne_zero (Ioo_subset_Ico_self ht) (Ioo_subset_Ico_self hu)
      (by rw [← hc t (Ioo_subset_Icc_self ht), ← hc u (Ioo_subset_Icc_self hu), htu])
  · rw [hc 0 h0, hc 1 h1, circlePath_zero, circlePath_one]
  · have hz' : coord (e z) ^ 1 = 1 := hz
    rw [← pow_one (coord (e z)), hz', hc 0 h0, circlePath_zero]
    simp

end Circles

end Skein.PolygonArcs

end
