/-
Tests for the map to the circle of an integral cocycle.
-/
import Canon.Lemmas.FurtherNotions.SimplicialCocycle
import Canon.Published3.SimplicialComplex.CocycleCircleMap
import Canon.Triangulation.Basic

/-!
# Tests for `Published3.cocycleCircleMap`

* On a simplex each vertex gives the same formula, and the map is continuous.
* The edge from `a` to `b` runs `n a b` times around the circle.
* The map has a continuous logarithm if and only if the cocycle is a coboundary.
* A quarter of an edge with the value `1` makes a quarter turn.
-/

namespace Published3.CocycleCircleMapSanity

open AbstractSimplicialComplex Published2 Real Set unitInterval

variable {V : Type*} [Fintype V] [DecidableEq V] {K : AbstractSimplicialComplex V}
  (c : SimplicialCocycle K (Multiplicative ℤ))

/-- The number that an integral cocycle gives to an edge. -/
def number (a b : V) : ℤ := (c a b).toAdd

variable {c}

omit [Fintype V] in
/-- The numbers of a cocycle add up on the simplices. -/
theorem number_add {s : Finset V} (hs : s ∈ K) {a b d : V} (ha : a ∈ s) (hb : b ∈ s) (hd : d ∈ s) :
    number c a b + number c b d = number c a d :=
  congrArg Multiplicative.toAdd (c.mul_apply hs ha hb hd)

/-- On a simplex each of its vertices gives the same formula. -/
theorem cocycleCircleMap_eq {s : Finset V} (hs : s ∈ K) {a : V} (ha : a ∈ s) {x : V → ℝ}
    (hx : x ∈ closedFace s) :
    cocycleCircleMap (number c) x = Circle.exp (2 * π * ∑ v, x v * number c a v) := by
  have h : ∃ a, x a ≠ 0 := by
    by_contra! h
    have h1 := hx.1.2
    rw [Finset.sum_eq_zero fun v _ => h v] at h1
    exact zero_ne_one h1
  have hb : h.choose ∈ s := by_contra fun hb => h.choose_spec (hx.2 _ hb)
  rw [cocycleCircleMap, dif_pos h]
  generalize h.choose = b at hb
  refine Circle.exp_eq_exp.2 ⟨number c b a, ?_⟩
  have key : ∀ v, x v * number c b v = x v * number c a v + x v * number c b a := fun v => by
    by_cases hv : v ∈ s
    · rw [← number_add hs hb ha hv]
      push_cast
      ring
    · simp [hx.2 v hv]
  rw [Finset.sum_congr rfl fun v _ => key v, Finset.sum_add_distrib, ← Finset.sum_mul, hx.1.2]
  ring

variable (c) in
/-- The map is continuous on the realisation. -/
theorem continuous_cocycleCircleMap :
    Continuous fun x : K.stdRealization => cocycleCircleMap (number c) x := by
  refine (locallyFinite_of_finite fun s : K.faces => {x : K.stdRealization | x.1 ∈ closedFace s.1}
    ).continuous ?_ ?_ ?_
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨s, hs, hx⟩ := mem_iUnion₂.1 x.2
    exact mem_iUnion.2 ⟨⟨s, hs⟩, hx⟩
  · intro s
    have h : IsClosed (closedFace s.1) := by
      have h1 : closedFace s.1 = stdSimplex ℝ V ∩ ⋂ i ∉ s.1, {x | x i = 0} := by
        ext x
        simp [closedFace]
      rw [h1]
      exact (isClosed_stdSimplex ℝ V).inter (isClosed_biInter fun i _ =>
        isClosed_singleton.preimage (continuous_apply i))
    exact h.preimage continuous_subtype_val
  · rintro ⟨s, hs⟩
    obtain ⟨a, ha⟩ := (K.isRelLowerSet_faces hs).1
    refine ContinuousOn.congr
      (f := fun x : K.stdRealization => Circle.exp (2 * π * ∑ v, x.1 v * (number c a v : ℝ)))
      (Circle.exp.continuous.comp (continuous_const.mul (continuous_finsetSum _ fun v _ =>
        ((continuous_apply v).comp continuous_subtype_val).mul_const _))).continuousOn
      fun x hx => ?_
    exact cocycleCircleMap_eq hs ha hx

/-- The points of the edge from `a` to `b`. -/
theorem edge_mem (a b : V) (t : I) :
    (1 - t : ℝ) • Pi.single a 1 + (t : ℝ) • Pi.single b 1 ∈ closedFace {a, b} := by
  refine ⟨(convex_stdSimplex ℝ V) (single_mem_stdSimplex ℝ a) (single_mem_stdSimplex ℝ b)
    (sub_nonneg.2 t.2.2) t.2.1 (by ring), fun v hv => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
  simp [hv.1, hv.2]

variable (c) in
/-- The edge from `a` to `b` runs as often around the circle as the cocycle says. -/
theorem cocycleCircleMap_edge {a b : V} (hab : {a, b} ∈ K) (t : I) :
    cocycleCircleMap (number c) ((1 - t : ℝ) • Pi.single a 1 + (t : ℝ) • Pi.single b 1) =
      Circle.exp (2 * π * (t * number c a b)) := by
  have h0 : number c a a = 0 := congrArg Multiplicative.toAdd (c.map_self a)
  rw [cocycleCircleMap_eq hab (Finset.mem_insert_self a _) (edge_mem a b t)]
  simp [add_mul, Finset.sum_add_distrib, Pi.single_apply, h0]

variable (c) in
/-- The map has a continuous logarithm if and only if the cocycle is a coboundary. -/
theorem exists_logarithm_iff :
    (∃ g : C(K.stdRealization, ℝ), ∀ x, cocycleCircleMap (number c) x.1 = Circle.exp (g x)) ↔
      c.IsCoboundary := by
  constructor
  · rintro ⟨g, hg⟩
    let p (a : V) : K.stdRealization := ⟨Pi.single a 1, mem_biUnion (K.singleton_mem a)
      ⟨single_mem_stdSimplex ℝ a, fun v hv => by simp [Finset.notMem_singleton.1 hv]⟩⟩
    have hk : ∀ a, ∃ k : ℤ, g (p a) = k * (2 * π) := fun a => by
      have ha : {a, a} ∈ K := by
        rw [Finset.pair_eq_singleton]
        exact K.singleton_mem a
      refine Circle.exp_eq_one.1 ((hg (p a)).symm.trans ?_)
      simpa [p] using cocycleCircleMap_edge c ha 0
    choose k hk using hk
    refine ⟨fun a => .ofAdd (k a), fun a b hab => Multiplicative.toAdd.injective ?_⟩
    rw [toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_ofAdd, neg_add_eq_sub]
    change number c a b = k b - k a
    let γ (t : I) : K.stdRealization := ⟨_, mem_biUnion hab (edge_mem a b t)⟩
    have hγ : Continuous γ := by
      refine Continuous.subtype_mk ?_ _
      fun_prop
    have h := Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun t => g (γ t))
      (g₂ := fun t : I => k a * (2 * π) + 2 * π * (t * number c a b)) (g.continuous.comp hγ)
      (by fun_prop) (funext fun t => ?_) 0 ?_
    · have h1 := congrFun h 1
      have hb : γ 1 = p b := Subtype.ext (by simp [γ, p])
      rw [hb, hk] at h1
      have h2 : (number c a b : ℝ) = k b - k a := by
        refine mul_left_cancel₀ two_pi_pos.ne' ?_
        rw [Icc.coe_one] at h1
        linarith
      exact_mod_cast h2
    · refine (hg (γ t)).symm.trans ((cocycleCircleMap_edge c hab t).trans ?_)
      exact Circle.exp_eq_exp.2 ⟨-k a, by push_cast; ring⟩
    · have ha : γ 0 = p a := Subtype.ext (by simp [γ, p])
      simp [ha, hk]
  · rintro ⟨k, hk⟩
    refine ⟨⟨fun x => 2 * π * ∑ v, x.1 v * (k v).toAdd, continuous_const.mul
      (continuous_finsetSum _ fun v _ => ((continuous_apply v).comp
        continuous_subtype_val).mul_const _)⟩, fun x => ?_⟩
    obtain ⟨s, hs, hx⟩ := mem_iUnion₂.1 x.2
    obtain ⟨a, ha⟩ := (K.isRelLowerSet_faces hs).1
    rw [cocycleCircleMap_eq hs ha hx]
    have key : ∀ v, x.1 v * number c a v = x.1 v * (k v).toAdd - x.1 v * (k a).toAdd := fun v => by
      by_cases hv : v ∈ s
      · have h1 : number c a v = -(k a).toAdd + (k v).toAdd :=
          congrArg Multiplicative.toAdd (hk a v ((K.isRelLowerSet_faces hs).2
            (Finset.insert_subset ha (Finset.singleton_subset_iff.2 hv)) (by simp)))
        rw [h1]
        push_cast
        ring
      · simp [hx.2 v hv]
    refine Circle.exp_eq_exp.2 ⟨-(k a).toAdd, ?_⟩
    simp only [key, Finset.sum_sub_distrib, ← Finset.sum_mul, hx.1.2, ContinuousMap.coe_mk]
    push_cast
    ring

/-- The point at a quarter of an edge with the value `1` makes a quarter turn. -/
theorem cocycleCircleMap_quarter :
    cocycleCircleMap ![![0, 1], ![-1, 0]] ![3 / 4, 1 / 4] = Circle.exp (π / 2) := by
  have h0 : ∀ a b c : Fin 2, (![![0, 1], ![-1, 0]] a b + ![![0, 1], ![-1, 0]] b c : ℤ) =
      ![![0, 1], ![-1, 0]] a c := by decide
  obtain ⟨c, hc, -⟩ := (SimplicialCocycle.existsUnique_iff (K := (⊤ : AbstractSimplicialComplex _))
    (z := fun a b => Multiplicative.ofAdd ((![![0, 1], ![-1, 0]] : Fin 2 → Fin 2 → ℤ) a b))).2
      fun _ _ a _ b _ c _ => congrArg Multiplicative.ofAdd (h0 a b c)
  have hn : number c = ![![0, 1], ![-1, 0]] := funext₂ fun a b =>
    congrArg Multiplicative.toAdd (hc a b (Finset.insert_nonempty _ _))
  have h := cocycleCircleMap_edge c (Finset.insert_nonempty 0 {1}) ⟨1 / 4, by norm_num, by norm_num⟩
  rw [hn] at h
  refine (congrArg _ ?_).trans (h.trans (congrArg _ ?_))
  · ext i
    fin_cases i <;> norm_num
  · norm_num
    ring

end Published3.CocycleCircleMapSanity
