/-
Tests for link cobordisms that are products near a time.
-/
import Canon.Lemmas.Knot.Cobordism.Examples
import Canon.Lemmas.Knot.Cobordism.Isotopy
import Canon.Lemmas.Knot.Cobordism.Symm
import Canon.Lemmas.Links3.Knot.CollarSlice
import Canon.Published3.LinkCobordism.ProductAt

/-!
# Tests for `Published3.LinkCobordism.IsProductAt`

* Near a time at which a link cobordism is a product, its surface is the product of the link with an
  interval, and its orientation is positive on (velocity of the link, vector to later times).
* Every link cobordism is a product near both ends, and the cylinder over a link is one near every
  time.
* What fails: the cap at the time at which the circle is born, the cylinder over a knot with the
  reversed knot, and a cylinder that is bent in the middle, at the time at which it turns back.
  There the slice is a link and the tangent planes are those of a product, but the slices before and
  after are other links.
-/

namespace Published3.LinkCobordism
namespace ProductAtSanity

open Knot Filter
open scoped Manifold ContDiff Topology

variable {n₀ n₁ n m : ℕ} {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {S : LinkCobordism L₀ L₁} {t : ℝ}
  {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- Property: over an open set of times a collar over a link is a product. -/
theorem isProductAt_of_isCollarOn {I : Set ℝ} (h : IsCollarOn S.carrier S.coframe I L)
    (hI : IsOpen I) (ht : t ∈ I) : IsProductAt S t L := by
  filter_upwards [hI.mem_nhds ht] with u hu
  exact ⟨(h u hu).1, fun i s => h.exists_isPositiveChart hI hu i s⟩

/-- Value: near a time at which a link cobordism is a product, its surface is the product of the
link with an interval of times. -/
theorem exists_eq_prod (h : IsProductAt S t L) :
    ∃ ε > 0, S.carrier ∩ {p | p.2 ∈ Set.Ioo (t - ε) (t + ε)} =
      L.carrier ×ˢ Set.Ioo (t - ε) (t + ε) := by
  obtain ⟨ε, hε, hs⟩ := Metric.eventually_nhds_iff_ball.1 h
  rw [Real.ball_eq_Ioo] at hs
  refine ⟨ε, hε, Set.ext fun p => ?_⟩
  exact ⟨fun hp => ⟨((hs _ hp.2).1 p.1).1 hp.1, hp.2⟩, fun hp => ⟨((hs _ hp.2).1 p.1).2 hp.1, hp.2⟩⟩

/-- Value: at a time at which a link cobordism is a product, it is oriented by (velocity of the
link, vector to later times). -/
theorem wedge_pos (h : IsProductAt S t L) (i : Fin n) (s : ℝ) :
    0 < wedge (S.coframe (L i s, t)) (deriv (L i) s, 0) (0, 1) := by
  obtain ⟨V, φ, hφ, q, hq, hqp, hx, hy⟩ := h.self_of_nhds.2 i s
  have hL : ContDiff ℝ ∞ fun p : ℝ × ℝ => (fun _ : ℝ => L) p.1 i p.2 :=
    (L.contDiff i).comp contDiff_snd
  have hd : fderiv ℝ (fun x : ℝ × ℝ => (L i x.1, x.2)) (s, t) (0, 1) = (0, 1) := by
    rw [Link.fderiv_traceMap_snd (fun _ => L) hL (s, t)]
    refine Prod.ext ?_ rfl
    have hc : HasFDerivAt (fun p : ℝ × ℝ => L i p.2) _ (t, s) :=
      ((L.contDiff i).differentiable (by simp) s).hasFDerivAt.comp (t, s) hasFDerivAt_snd
    show fderiv ℝ (fun p : ℝ × ℝ => L i p.2) (t, s) (1, 0) = 0
    rw [hc.fderiv]
    simp
  have hmem : ∀ᶠ x : ℝ × ℝ in 𝓝 (s, t), (L i x.1, x.2) ∈ S.carrier := by
    filter_upwards [(continuous_snd.tendsto (s, t)).eventually h] with x hx
    exact (hx.1 _).2 (L.apply_mem_carrier i x.1)
  obtain ⟨⟨a, b⟩, hab⟩ := hφ.fderiv_mem_range_of_eventually_mem
    (((L.contDiff i).comp contDiff_fst).prodMk contDiff_snd |>.differentiable (by simp) (s, t))
    hmem hq hqp.symm (0, 1)
  set A := fderiv ℝ φ q
  have hA : A (a, b) = a • A (1, 0) + b • A (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  have hv : ((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ)) = a • A (1, 0) + b • A (0, 1) := by
    rw [← hA, ← hd]
    exact hab.symm
  have hb : 0 < b := by
    have h2 := congrArg Prod.snd hv
    simp only [hx, Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, zero_add] at h2
    exact (mul_pos_iff_of_pos_right hy).1 (h2 ▸ one_pos)
  have hw := hφ.wedge_pos hq
  rw [hqp] at hw
  have e : wedge (S.coframe (L i s, t)) (A (1, 0)) (a • A (1, 0) + b • A (0, 1)) =
      b * wedge (S.coframe (L i s, t)) (A (1, 0)) (A (0, 1)) := by
    simp only [wedge, map_add, map_smul, smul_eq_mul]
    ring
  rw [← hx, hv, e]
  exact mul_pos hb hw

/-- Example: every link cobordism is a product near its two ends. -/
theorem isProductAt_ends (S : LinkCobordism L₀ L₁) : IsProductAt S 0 L₀ ∧ IsProductAt S 1 L₁ := by
  obtain ⟨ε, hε, h⟩ := S.bottom'
  obtain ⟨ε', hε', h'⟩ := S.top'
  exact ⟨isProductAt_of_isCollarOn (I := Set.Iio ε) h isOpen_Iio hε,
    isProductAt_of_isCollarOn (I := Set.Ioi (1 - ε')) h' isOpen_Ioi (by simp [hε'])⟩

/-- Example: the cylinder over a link is a product near every time. -/
theorem isProductAt_cylinder
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (t : ℝ) :
    IsProductAt (LinkCobordism.cylinder L) t L :=
  isProductAt_of_isCollarOn (LinkCobordism.cylinder_isCollarOn L) isOpen_univ (Set.mem_univ t)

/-- Non-example: the cap is no product near the time `1 / 2`, at which its circle is born. -/
theorem not_isProductAt_capCobordism : ¬ IsProductAt capCobordism (1 / 2) L := fun h =>
  Link.not_forall_mem_carrier_iff_eq 0 fun x =>
    (h.self_of_nhds.1 x).symm.trans (mem_capCobordism_half_iff x)

/-- Non-example: the cylinder over a link with a component is nowhere the product of the reversed
link. -/
theorem not_isProductAt_cylinder_reverse
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n + 1)) (t : ℝ) :
    ¬ IsProductAt (LinkCobordism.cylinder L) t L.reverse := by
  intro h
  have h1 := wedge_pos h 0 0
  have h2 := wedge_pos (isProductAt_cylinder L t) 0 0
  have hd : deriv (L.reverse 0) 0 = -deriv (L 0) 0 := by
    simp [Link.reverse, Link.reorient, Link.flip_true, deriv_comp_neg]
  have e : ((-deriv (L 0) 0, 0) : EuclideanSpace ℝ (Fin 3) × ℝ) = -(deriv (L 0) 0, 0) := by simp
  rw [Link.reverse_apply, neg_zero, hd, e] at h1
  simp only [wedge, map_neg] at h1 h2
  linarith

/-- Non-example: a cylinder that is bent in the middle is no product near the time `1 / 2` at which
it turns back. -/
theorem not_isProductAt_shearedCylinder
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n + 1))
    {e : EuclideanSpace ℝ (Fin 3)} (he : e ≠ 0)
    (L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m) :
    ¬ IsProductAt (shearedCylinder L e) (1 / 2) L' := by
  intro h
  have hm : ∀ x u, (x, u) ∈ (shearedCylinder L e).carrier ↔ x - shearBump u • e ∈ L.carrier := by
    intro x u
    constructor
    · rintro ⟨⟨y, v⟩, hy, hp⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((shearDiffeo_apply e 1 (y, v)).symm.trans hp)
      have hy' : y ∈ L.carrier := hy
      simpa using hy'
    · intro hx
      exact ⟨(x - shearBump u • e, u), hx, by simp [shearDiffeo_apply]⟩
  obtain ⟨u, hu, hu'⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Set.Iio (1 / 2 : ℝ) ∈ 𝓝[<] (1 / 2))).exists
  have hlt : shearBump u < 1 := by
    have hu1 : u < 1 / 2 := hu'
    have h1 := Real.smoothTransition.lt_one_of_lt_one (x := 4 * u - 1) (by linarith)
    have h2 := Real.smoothTransition.nonneg (4 * u - 1)
    have h3 := Real.smoothTransition.le_one (3 - 4 * u)
    have h4 := Real.smoothTransition.nonneg (3 - 4 * u)
    rw [shearBump]
    nlinarith
  obtain ⟨x, hx, hx'⟩ := L.exists_add_notMem_carrier (e := (1 - shearBump u) • e)
    (smul_ne_zero (by linarith) he)
  have h1 := (h.self_of_nhds.1 (x + e)).1 ((hm _ _).2 (by
    rwa [shearBump_half, one_smul, add_sub_cancel_right]))
  have h2 := (hm _ _).1 ((hu.1 _).2 h1)
  refine hx' ?_
  rwa [sub_smul, one_smul, ← add_sub_assoc]

end ProductAtSanity
end Published3.LinkCobordism
