/-
The Turaev–Viro invariant at odd levels of the 3-sphere glued from one tetrahedron to one vertex.
-/
import Canon.Lemmas.QuantumTeichmuller.TrefoilSphere.Sphere
import Canon.Lemmas.TuraevViro.FoldedTetrahedron.GrowthRate

/-!
# The one-vertex sphere at every odd level

The gluing has two edges, one of degree one.  Its colour `b` is summed against the symbol
`{a a a; b a a}` with the weight `[b + 1]`, and orthogonality leaves only the colouring by `0`.

## Main results

* `TuraevViro.OneVertexSphere.invariantOdd_eq`: the sphere made of one tetrahedron with one
  vertex has `TV_r = η_r² / 2`, as the folded tetrahedron with two vertices does.
-/

open QuantumGroup Finset
open scoped Real

noncomputable section

namespace TuraevViro.OneVertexSphere

open FoldedTetrahedron (balancedInt_one)

/-- Exchanging the two opposite edges `{2, 3}` and `{0, 3}` of a symbol whose four other colours
agree does not change it. -/
theorem turaevViroSixJSymbol_last_eq_fourth (r a b : ℕ) :
    turaevViroSixJSymbol r a a a a a b = turaevViroSixJSymbol r a a a b a a := by
  have hI : a + a + a + a + a + b = a + a + a + b + a + a := by ring
  have hF : racahFaceSum a a a a a b = ![(a + a + a) / 2, (a + a + b) / 2, (a + a + b) / 2,
      (a + a + a) / 2] := rfl
  have hF' : racahFaceSum a a a b a a = ![(a + a + a) / 2, (a + a + a) / 2, (a + b + a) / 2,
      (a + b + a) / 2] := rfl
  have hQ : racahQuadSum a a a a a b = ![(a + a + a + a) / 2, (a + a + a + b) / 2,
      (a + a + a + b) / 2] := rfl
  have hQ' : racahQuadSum a a a b a a = ![(a + a + b + a) / 2, (a + a + b + a) / 2,
      (a + a + a + a) / 2] := rfl
  have hR : ∀ F : ℕ → ℂ, racahSum F a a a a a b = racahSum F a a a b a a := fun F => by
    have e : a + b + a = a + a + b := by ring
    have e' : a + a + b + a = a + a + a + b := by ring
    simp only [racahSum, hF, hF', hQ, hQ', e, e', Fin.prod_univ_four, Fin.prod_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine sum_congr ?_ fun z _ => by ring
    congr 1 <;> omega
  have ht : triangleCoefficient (turaevViroRoot r) ((a : ℚ) / 2) ((a : ℚ) / 2) ((b : ℚ) / 2) =
      triangleCoefficient (turaevViroRoot r) ((a : ℚ) / 2) ((b : ℚ) / 2) ((a : ℚ) / 2) := by
    rw [triangleCoefficient_turaevViroRoot, triangleCoefficient_turaevViroRoot]
    congr 1
    rw [show (a + b + a) / 2 = (a + a + b) / 2 by omega,
      show (a + b - a) / 2 = (b + a - a) / 2 by omega]
    ring
  rw [turaevViroSixJSymbol, turaevViroSixJSymbol, hI, hR, ht]
  ring

variable {r : ℕ}

/-- The sum over the colour of the edge of degree one leaves only the colouring by `0`. -/
theorem sum_colours (hr : Odd r) (hr3 : 3 ≤ r) :
    (∑ a ∈ range (r - 1), ∑ b ∈ range (r - 1),
      if (Admissible r a a b ∧ Admissible r a a a) ∧ Even a ∧ Even b then
        (-1 : ℂ) ^ a * QuantumGroup.qInt (turaevViroRoot r) ((a : ℤ) + 1) *
            ((-1 : ℂ) ^ b * QuantumGroup.qInt (turaevViroRoot r) ((b : ℤ) + 1)) *
          turaevViroSixJSymbol r a a a b a a
      else 0) = 1 := by
  obtain ⟨n, rfl⟩ := hr
  have key : ∀ a : ℕ, Even a → Admissible (2 * n + 1) a a a →
      (∑ b ∈ range (2 * n),
        if Admissible (2 * n + 1) a a b ∧ Even b then
          balancedInt (turaevViroRoot (2 * n + 1)) ((b : ℤ) + 1) *
            turaevViroSixJSymbol (2 * n + 1) a a a b a a
        else 0) =
      if a = 0 then balancedInt (turaevViroRoot (2 * n + 1)) ((a : ℤ) + 1) else 0 := by
    intro a hae hadm
    obtain ⟨s, rfl⟩ := hae
    obtain ⟨h1, -, -, -, -, -, -, h2⟩ := hadm
    have hs := FoldedTetrahedron.sum_balancedInt_mul_sixJ (odd_two_mul_add_one n) hr3
      (c := s + s) h1 ⟨s, rfl⟩ (s := s) (by omega)
    simp only [two_mul s] at hs
    simp only [show (s + s = 0 ↔ s = 0) from by omega]
    refine Eq.trans ?_ hs
    rw [FoldedTetrahedron.sum_range_two_mul]
    have hodd : ∀ t : ℕ, ¬ Even (2 * t + 1) := fun t => by
      rintro ⟨u, hu⟩
      omega
    simp only [hodd, and_false, if_false, add_zero, even_two_mul, and_true]
    rw [← sum_filter]
    refine sum_congr ?_ fun t _ => by push_cast; rfl
    ext t
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨-, -, -, -, h4, -, -, -, h8⟩
      omega
    · intro ht
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        ⟨s + s + t, by ring⟩, by omega⟩
  rw [Nat.add_sub_cancel, sum_eq_single 0]
  · have h0 := key 0 Even.zero
      ⟨by omega, by omega, by omega, le_rfl, le_rfl, le_rfl, Even.zero, by omega⟩
    rw [if_pos rfl, Nat.cast_zero, zero_add, balancedInt_one] at h0
    calc _ = (∑ b ∈ range (2 * n),
          if Admissible (2 * n + 1) 0 0 b ∧ Even b then
            balancedInt (turaevViroRoot (2 * n + 1)) ((b : ℤ) + 1) *
              turaevViroSixJSymbol (2 * n + 1) 0 0 0 b 0 0
          else 0) := by
          refine sum_congr rfl fun b _ => ?_
          have hadm : Admissible (2 * n + 1) 0 0 0 :=
            ⟨by omega, by omega, by omega, le_rfl, le_rfl, le_rfl, Even.zero, by omega⟩
          by_cases hb : Admissible (2 * n + 1) 0 0 b ∧ Even b
          · rw [if_pos ⟨⟨hb.1, hadm⟩, Even.zero, hb.2⟩, if_pos hb, hb.2.neg_one_pow,
              ← balancedInt_eq_qInt, ← balancedInt_eq_qInt, Nat.cast_zero, zero_add,
              balancedInt_one]
            ring
          · rw [if_neg fun h => hb ⟨h.1.1, h.2.2⟩, if_neg hb]
      _ = 1 := h0
  · intro a _ ha
    by_cases h : Admissible (2 * n + 1) a a a ∧ Even a
    · have h' := key a h.2 h.1
      rw [if_neg ha] at h'
      calc _ = (balancedInt (turaevViroRoot (2 * n + 1)) ((a : ℤ) + 1)) *
            ∑ b ∈ range (2 * n),
              if Admissible (2 * n + 1) a a b ∧ Even b then
                balancedInt (turaevViroRoot (2 * n + 1)) ((b : ℤ) + 1) *
                  turaevViroSixJSymbol (2 * n + 1) a a a b a a
              else 0 := by
            rw [mul_sum]
            refine sum_congr rfl fun b _ => ?_
            by_cases hb : Admissible (2 * n + 1) a a b ∧ Even b
            · rw [if_pos ⟨⟨hb.1, h.1⟩, h.2, hb.2⟩, if_pos hb, h.2.neg_one_pow, hb.2.neg_one_pow,
                ← balancedInt_eq_qInt, ← balancedInt_eq_qInt]
              ring
            · rw [if_neg fun h => hb ⟨h.1.1, h.2.2⟩, if_neg hb, mul_zero]
        _ = 0 := by rw [h', mul_zero]
    · exact sum_eq_zero fun b _ => if_neg fun hb => h ⟨hb.1.2, hb.2.1⟩
  · intro h
    exact absurd (mem_range.2 (by omega)) h

/-! ### The sphere with one vertex -/

open QuantumTeichmuller.TrefoilSphere (side perm triangulation)

/-- Whether an edge is `{0, 3}`, the edge of degree one. -/
def isFold (x : Unit × TetEdge) : Bool :=
  decide (x.2.1 = {0, 3})

/-- The one-vertex triangulation of the sphere has two edges, `{0, 3}` and the class of the five
others. -/
def edgeEquiv : triangulation.Edge ≃ Bool :=
  quotEquivOfLabel (r := triangulation.EdgeStep) isFold
    (fun b => ((), if b then TetEdge.mk' 0 3 (by decide) else TetEdge.mk' 0 1 (by decide)))
    (by
      rintro ⟨⟨⟩, s⟩ ⟨⟨⟩, s'⟩ ⟨f, -, h2, -, h4⟩
      have key : ∀ (f : Fin 2) (s s' : TetEdge), (side (f, false)).2 ∉ s.1 →
          s'.1 = s.1.image (perm f) → isFold ((), s) = isFold ((), s') := by decide
      exact key f s s' h2 h4)
    (by decide)
    (by
      have step : ∀ (f : Fin 2) (s s' : TetEdge), (side (f, false)).2 ∉ s.1 →
          s'.1 = s.1.image (perm f) → Quot.mk triangulation.EdgeStep ((), s) =
            Quot.mk triangulation.EdgeStep ((), s') :=
        fun f s s' h h' => Quot.sound ⟨f, rfl, h, rfl, h'⟩
      have h12 := step 0 (TetEdge.mk' 0 1 (by decide)) (TetEdge.mk' 1 2 (by decide)) (by decide)
        (by decide)
      have h23 := step 0 (TetEdge.mk' 1 2 (by decide)) (TetEdge.mk' 2 3 (by decide)) (by decide)
        (by decide)
      have h13 := step 0 (TetEdge.mk' 0 2 (by decide)) (TetEdge.mk' 1 3 (by decide)) (by decide)
        (by decide)
      have h01 := step 1 (TetEdge.mk' 0 2 (by decide)) (TetEdge.mk' 0 1 (by decide)) (by decide)
        (by decide)
      rintro ⟨⟨⟩, s⟩
      have cases : ∀ s : TetEdge, s = TetEdge.mk' 0 1 (by decide) ∨
          s = TetEdge.mk' 0 2 (by decide) ∨ s = TetEdge.mk' 0 3 (by decide) ∨
          s = TetEdge.mk' 1 2 (by decide) ∨ s = TetEdge.mk' 1 3 (by decide) ∨
          s = TetEdge.mk' 2 3 (by decide) := by decide
      rcases cases s with rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      · exact h01
      · rfl
      · exact h12.symm
      · exact h13.symm.trans h01
      · exact h23.symm.trans h12.symm)

/-- The colouring with `b` on the edge of degree one and `a` on the other. -/
def colouring (a b : ℕ) : triangulation.Edge → ℕ :=
  fun e => if edgeEquiv e then b else a

/-- The admissible colourings with even colours. -/
theorem mem_colourings_iff (f : triangulation.Edge → ℕ) :
    (f ∈ triangulation.admissibleColourings r ∧ ∀ e, Even (f e)) ↔
      ∃ a b, ((Admissible r a a b ∧ Admissible r a a a) ∧ Even a ∧ Even b) ∧
        colouring a b = f := by
  classical
  have hside : ∀ (g : triangulation.Edge → ℕ) (i : Fin 4),
      ({(triangulation.sideColours g ((), i)).1, (triangulation.sideColours g ((), i)).2.1,
        (triangulation.sideColours g ((), i)).2.2} : Multiset ℕ) =
      {g (edgeEquiv.symm false), g (edgeEquiv.symm false),
        g (edgeEquiv.symm (if i = 1 ∨ i = 2 then true else false))} := by
    intro g i
    have hc : ∀ (a b : Fin 4) (h : a ≠ b), triangulation.colour g () a b h =
        g (edgeEquiv.symm (isFold ((), TetEdge.mk' a b h))) := by
      intro a b h
      rw [GluedTetrahedra.colour_eq]
      congr 1
      exact (edgeEquiv.symm_apply_apply _).symm
    have key : ∀ i : Fin 4,
        ({isFold ((), TetEdge.mk' (i.succAbove 0) (i.succAbove 1) (succAbove_ne i (by decide))),
          isFold ((), TetEdge.mk' (i.succAbove 0) (i.succAbove 2) (succAbove_ne i (by decide))),
          isFold ((), TetEdge.mk' (i.succAbove 1) (i.succAbove 2) (succAbove_ne i (by decide)))} :
            Multiset Bool) = {false, false, if i = 1 ∨ i = 2 then true else false} := by decide
    have hmap := congrArg (Multiset.map fun l => g (edgeEquiv.symm l)) (key i)
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton] at hmap ⊢
    simp only [GluedTetrahedra.sideColours, hc]
    exact hmap
  simp only [GluedTetrahedra.admissibleColourings, mem_filter, Fintype.mem_piFinset, mem_range]
  constructor
  · rintro ⟨⟨-, hadm⟩, heven⟩
    refine ⟨f (edgeEquiv.symm false), f (edgeEquiv.symm true),
      ⟨⟨?_, ?_⟩, heven _, heven _⟩, ?_⟩
    · have h := hadm ((), 1)
      rw [admissible_congr (hside f 1)] at h
      simpa using h
    · have h := hadm ((), 0)
      rw [admissible_congr (hside f 0)] at h
      simpa using h
    · funext e
      obtain ⟨i, rfl⟩ := edgeEquiv.symm.surjective e
      cases i <;> simp [colouring]
  · rintro ⟨a, b, ⟨⟨hab, haa⟩, ha, hb⟩, rfl⟩
    refine ⟨⟨fun e => ?_, ?_⟩, fun e => ?_⟩
    · have ha' := hab.1
      have hb' := hab.2.2.1
      unfold colouring
      split_ifs <;> omega
    · rintro ⟨⟨⟩, i⟩
      rw [admissible_congr (hside _ i)]
      simp only [colouring, Equiv.apply_symm_apply, Bool.false_eq_true, if_false]
      by_cases h : i = 1 ∨ i = 2
      · simpa [h] using hab
      · simpa [h] using haa
    · unfold colouring
      split_ifs <;> assumption

/-- The one-vertex triangulation of the 3-sphere has the invariant `η_r² / 2` at every odd level
`r ≥ 3`. -/
theorem invariantOdd_eq (hr : Odd r) (hr3 : 3 ≤ r) :
    triangulation.invariantOdd r =
      ((2 * Real.sin (2 * π / r) / Real.sqrt r : ℝ) : ℂ) ^ 2 / 2 := by
  classical
  have : ConnectedSpace ↥(Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    haveI := Manifold.connectedSpace_sphere 3
    (Homeomorph.Set.univ _).symm.surjective.connectedSpace (Homeomorph.Set.univ _).symm.continuous
  have hcomp : triangulation.numClosedComponents = 1 :=
    natCard_components_avoiding_empty (Set.eq_empty_iff_forall_notMem.2
      fun x ⟨t, p, a, ha, _⟩ => ha.elim)
  have hrank : Module.finrank (ZMod 2) (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{0} (ZMod 2)) 2).obj (ModuleCat.of (ZMod 2) (ZMod 2))).obj
        (TopCat.of ↥(Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))) = 0 :=
    (LinearEquiv.finrank_eq (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{0} (ZMod 2)) 2).obj (ModuleCat.of (ZMod 2) (ZMod 2))).mapIso
        (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          (Homeomorph.Set.univ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))).toLinearEquiv).trans
      finrank_singularHomology_two_sphere
  have hset : (triangulation.admissibleColourings r).filter (fun c => ∀ e, Even (c e)) =
      ((range (r - 1) ×ˢ range (r - 1)).filter fun p =>
        (Admissible r p.1 p.1 p.2 ∧ Admissible r p.1 p.1 p.1) ∧ Even p.1 ∧ Even p.2).image
          fun p => colouring p.1 p.2 := by
    ext f
    rw [mem_filter, mem_colourings_iff]
    simp only [mem_image, mem_filter, mem_product, mem_range, Prod.exists]
    constructor
    · rintro ⟨a, b, h, rfl⟩
      have h₁ := h.1.1.1
      have h₂ := h.1.1.2.2.1
      exact ⟨a, b, ⟨⟨by omega, by omega⟩, h⟩, rfl⟩
    · rintro ⟨a, b, ⟨-, h⟩, rfl⟩
      exact ⟨a, b, h, rfl⟩
  have hinj : Function.Injective fun p : ℕ × ℕ => colouring p.1 p.2 := fun p q h => by
    have h0 := congrFun h (edgeEquiv.symm false)
    have h1 := congrFun h (edgeEquiv.symm true)
    simp [colouring] at h0 h1
    exact Prod.ext h0 h1
  rw [GluedTetrahedra.invariantOdd, hrank, hcomp, QuantumTeichmuller.TrefoilSphere.card_vertex,
    hset, sum_image hinj.injOn, sum_filter, sum_product]
  have hsum : (∑ a ∈ range (r - 1), ∑ b ∈ range (r - 1),
      if (Admissible r a a b ∧ Admissible r a a a) ∧ Even a ∧ Even b then
        (∏ e : triangulation.Edge, (-1 : ℂ) ^ colouring a b e *
            QuantumGroup.qInt (turaevViroRoot r) (colouring a b e + 1)) *
          ∏ t : triangulation.Tet, turaevViroSixJSymbol r
            (triangulation.colour (colouring a b) t 0 1 (by decide))
            (triangulation.colour (colouring a b) t 0 2 (by decide))
            (triangulation.colour (colouring a b) t 1 2 (by decide))
            (triangulation.colour (colouring a b) t 2 3 (by decide))
            (triangulation.colour (colouring a b) t 1 3 (by decide))
            (triangulation.colour (colouring a b) t 0 3 (by decide))
      else 0) = 1 := by
    refine Eq.trans (sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_)
      (sum_colours hr hr3)
    refine if_congr Iff.rfl ?_ rfl
    have htet : ∀ g : triangulation.Tet → ℂ, ∏ x : triangulation.Tet, g x = g () :=
      fun g => Fintype.prod_unique (ι := Unit) g
    rw [htet, ← Equiv.prod_comp edgeEquiv.symm, Fintype.prod_bool]
    rw [show triangulation.colour (colouring a b) () 0 1 (by decide) = a from rfl,
      show triangulation.colour (colouring a b) () 0 2 (by decide) = a from rfl,
      show triangulation.colour (colouring a b) () 1 2 (by decide) = a from rfl,
      show triangulation.colour (colouring a b) () 2 3 (by decide) = a from rfl,
      show triangulation.colour (colouring a b) () 1 3 (by decide) = a from rfl,
      show triangulation.colour (colouring a b) () 0 3 (by decide) = b from rfl,
      turaevViroSixJSymbol_last_eq_fourth]
    simp only [colouring, Equiv.apply_symm_apply, Bool.false_eq_true, if_false, if_true]
    ring
  rw [hsum, mul_one, mul_one, show ((0 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = -1 by norm_num, zpow_neg_one]
  ring

end TuraevViro.OneVertexSphere

end
