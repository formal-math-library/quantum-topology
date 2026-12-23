import Canon.Quantum.HallConductance
import Canon.Quantum.FermionFock.Sanity
import Canon.Quantum.LatticeDist
import Canon.Lemmas.Quantum.HallConductance.TorusModel
import Canon.AlgebraicTopology.TQFT.Invertible.FreeFermion.Index
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Tests for the Hall conductance on a torus

The modes are the pairs of a site and an orbital; short lifts of small sets exist, in the `ℓ¹` and
the `ℓ∞` distance, and are unique up to a translation, so that the spread twist may be read on any
of them; terms outside its setting stay untwisted; the Hamiltonian twisted next to two lines is
gauge equivalent to the spread one with the same total fluxes, has period `2 π` and with opposite
fluxes is equivalent to the untwisted one; hopping across a line gains its flux, hopping by one
site with spread fluxes the share `θ / L`, and the hop back loses it; the gap is any positive
lower bound of the distance to the first excited level; a two-level family pins the sign and the
factor of the formula; hopping and a
chemical potential are charge-conserving terms, and the latter satisfies the hypotheses of the
quantisation theorem with vanishing conductance.
-/

namespace Quantum.HallConductanceTest
open HallTorus Fermion FermionFockTest

variable {L m : ℕ}

/-- A mode with given coordinates and orbital. -/
abbrev mk (a b : Fin L) (i : Fin m) : Mode L m := toLex (a, toLex (b, i))

/-- The site of a mode with given coordinates. -/
theorem siteOf_mk (a b : Fin L) (i : Fin m) :
    siteOf (mk a b i) = ![((a : ℕ) : ZMod L), ((b : ℕ) : ZMod L)] := rfl

/-- A mode lies over a set when its site does. -/
theorem mk_mem_siteModes (a b : Fin L) (i : Fin m) (X : Finset (Fin 2 → ZMod L)) :
    mk a b i ∈ siteModes X ↔ ![((a : ℕ) : ZMod L), ((b : ℕ) : ZMod L)] ∈ X := by
  simp [siteModes, siteOf_mk]

/-- The modes are the pairs of a site and an orbital. -/
noncomputable def modeEquiv [NeZero L] : Mode L m ≃ (Fin 2 → ZMod L) × Fin m where
  toFun p := (siteOf p, (ofLex (ofLex p).2).2)
  invFun q := mk ⟨(q.1 0).val, (q.1 0).val_lt⟩ ⟨(q.1 1).val, (q.1 1).val_lt⟩ q.2
  left_inv p := by
    obtain ⟨a, b⟩ := p
    obtain ⟨b, i⟩ := b
    show toLex (_, toLex (_, i)) = toLex (a, toLex (b, i))
    simp [siteOf, Fin.ext_iff]
    exact ⟨Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2⟩
  right_inv q := by
    refine Prod.ext (funext fun k => ?_) rfl
    fin_cases k <;> simp [siteOf]

/-- There are `m` modes at each of the `L²` sites. -/
theorem card_mode [NeZero L] : Fintype.card (Mode L m) = L ^ 2 * m := by
  rw [Fintype.card_congr modeEquiv]; simp

/-- The number of modes, counted without a choice of enumeration. -/
theorem natCard_mode [NeZero L] : Nat.card (Mode L m) = L ^ 2 * m := by
  rw [Nat.card_eq_fintype_card, card_mode]

/-- A set of sites has `m` modes at each of its sites. -/
theorem card_siteModes [NeZero L] (X : Finset (Fin 2 → ZMod L)) :
    (siteModes X : Finset (Mode L m)).card = X.card * m := by
  have : (siteModes X : Finset (Mode L m)) = (X ×ˢ Finset.univ).map modeEquiv.symm.toEmbedding := by
    ext p
    simp [siteModes, Finset.mem_map_equiv]
    rfl
  rw [this]; simp

/-- The modes at a site of a two-orbital torus are its two orbitals. -/
theorem siteModes_site :
    (siteModes {![(1 : ZMod 3), 2]} : Finset (Mode 3 2)) = {mk 1 2 0, mk 1 2 1} := by decide

/-- Coordinates zero are site zero, and the last coordinate is its neighbour across the seam. -/
theorem siteModes_seam :
    (siteModes {![(-1 : ZMod 4), 0]} : Finset (Mode 4 1)) = {mk 3 0 0} := by decide

/-- The modes of a union are the union of the modes, disjoint for disjoint sets. -/
theorem siteModes_union [NeZero L] (X Y : Finset (Fin 2 → ZMod L)) :
    (siteModes (X ∪ Y) : Finset (Mode L m)) = siteModes X ∪ siteModes Y ∧
      (Disjoint X Y → Disjoint (siteModes X : Finset (Mode L m)) (siteModes Y)) := by
  refine ⟨by ext p; simp [siteModes], fun h => Finset.disjoint_left.2 fun p hp hq => ?_⟩
  simp only [siteModes, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
  exact Finset.disjoint_left.1 h hp hq

/-- The charges of the sites of a set add up to the charge of the set. -/
theorem sum_card_inter (X : Finset (Fin 2 → ZMod L)) (S : Finset (Mode L m)) :
    ∑ x ∈ X, (S ∩ siteModes {x}).card = (S ∩ siteModes X).card := by
  rw [← Finset.card_biUnion]
  · congr 1
    ext p
    simp [siteModes, and_comm]
  · intro x _ y _ hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp hq
    simp [siteModes] at hp hq
    exact hxy (hp.2.symm.trans hq.2)

/-- The charge of a set of sites is the sum of the charges of its sites. -/
theorem charge_siteModes_eq_sum (X : Finset (Fin 2 → ZMod L)) :
    charge (siteModes X : Finset (Mode L m)) = ∑ x ∈ X, charge (siteModes {x}) := by
  refine ext_basis fun S => ?_
  simp only [sum_apply, charge_single, ← Finset.sum_smul, ← sum_card_inter X S, Nat.cast_sum]

/-! ### Lifts -/

/-- Representatives at most `R` apart in each coordinate, with `2 R < L`, are a short lift. -/
theorem isShortLift_of_abs_le {R : ℝ} (hR : 2 * R < L) {X : Finset (Fin 2 → ZMod L)}
    {f : (Fin 2 → ZMod L) → Fin 2 → ℤ} (h1 : ∀ x ∈ X, (fun k => (f x k : ZMod L)) = x)
    (h2 : ∀ x ∈ X, ∀ y ∈ X, ∀ k, ((|f x k - f y k| : ℤ) : ℝ) ≤ R) : IsShortLift X f := by
  refine ⟨h1, fun x hx y hy k => ?_⟩
  have hk := h2 x hx y hy k
  have : ((2 * |f x k - f y k| : ℤ) : ℝ) < ((L : ℤ) : ℝ) := by push_cast at hk ⊢; linarith
  exact_mod_cast this

/-- A short lift is unique up to a common translation by a multiple of the size. -/
theorem isShortLift_unique {X : Finset (Fin 2 → ZMod L)} {f g : (Fin 2 → ZMod L) → Fin 2 → ℤ}
    (hf : IsShortLift X f) (hg : IsShortLift X g) {x y : Fin 2 → ZMod L} (hx : x ∈ X) (hy : y ∈ X)
    (k : Fin 2) : f x k - g x k = f y k - g y k ∧ (L : ℤ) ∣ f x k - g x k := by
  refine ⟨by have := hf.sub_eq hx hy k; have := hg.sub_eq hx hy k; omega, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, congrFun (hf.1 x hx) k,
    congrFun (hg.1 x hx) k, sub_self]

/-- On a torus of size `L > 3 R` the sets of `ℓ∞` diameter at most `R` are those with a short lift
that moves their sites apart by at most `R` in each coordinate. -/
theorem diam_le_iff_exists_shortLift [NeZero L] {R : ℕ} (hL : 3 * R < L)
    {X : Finset (Fin 2 → ZMod L)} :
    (∀ x ∈ X, ∀ y ∈ X, torusDist x y ≤ R) ↔
      ∃ f, IsShortLift X f ∧ ∀ x ∈ X, ∀ y ∈ X, ∀ k, |f x k - f y k| ≤ (R : ℤ) := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨f, hf⟩ := exists_isShortLift hL h
    exact ⟨f, hf, fun x hx y hy k => hf.abs_sub_le hx hy (h x hx y hy) k⟩
  · rintro ⟨f, hf, h⟩ x hx y hy
    refine (LatticeDynamics.torusDist_le_iff x y R).2 fun k => ?_
    have := h x hx y hy k
    rw [hf.sub_eq hx hy k, Int.abs_eq_natAbs] at this
    exact_mod_cast this

/-- The source's distance on the torus: the sum of the two cyclic distances. -/
def taxiDist (x y : Fin 2 → ZMod L) : ℕ := ∑ k, (x k - y k).valMinAbs.natAbs

/-- A set of diameter at most `R` in the source's distance has a short lift of that diameter in the
plane. -/
theorem exists_isShortLift_taxi [NeZero L] {R : ℕ} (hL : 3 * R < L) {X : Finset (Fin 2 → ZMod L)}
    (hX : ∀ x ∈ X, ∀ y ∈ X, taxiDist x y ≤ R) :
    ∃ f, IsShortLift X f ∧
      ∀ x ∈ X, ∀ y ∈ X, |f x 0 - f y 0| + |f x 1 - f y 1| ≤ (R : ℤ) := by
  obtain ⟨f, hf⟩ := exists_isShortLift hL (X := X) fun x hx y hy =>
    (LatticeDynamics.torusDist_le_iff x y R).2 fun k =>
      (Finset.single_le_sum (f := fun j => (x j - y j).valMinAbs.natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ k)).trans (hX x hx y hy)
  refine ⟨f, hf, fun x hx y hy => ?_⟩
  have h := hX x hx y hy
  simp only [taxiDist, Fin.sum_univ_two] at h
  rw [hf.sub_eq hx hy 0, hf.sub_eq hx hy 1, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
  exact_mod_cast h

/-- Across the seam a pair of neighbours is lifted past the edge, not by its own coordinates. -/
theorem isShortLift_seam :
    IsShortLift {![(0 : ZMod 10), 0], ![9, 0]} (fun x => ![(x 0).valMinAbs, (x 1).valMinAbs]) ∧
      ¬ IsShortLift {![(0 : ZMod 10), 0], ![9, 0]} (fun x => ![((x 0).val : ℤ), (x 1).val]) := by
  have h9 : (9 : ZMod 10).valMinAbs = -1 := by decide
  have v9 : (9 : ZMod 10).val = 9 := by decide
  refine ⟨⟨fun x _ => funext fun k => by fin_cases k <;> simp, ?_⟩, fun h => ?_⟩
  · intro x hx y hy k
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> fin_cases k <;> simp [h9]
  · have := h.2 ![0, 0] (by simp) ![9, 0] (by simp) 0
    norm_num [v9] at this

/-- A lift short along the first axis alone is not short. -/
theorem not_isShortLift_second :
    ¬ IsShortLift {![(0 : ZMod 10), 0], ![0, 9]} (fun x => ![((x 0).val : ℤ), (x 1).val]) := by
  intro h
  have v9 : (9 : ZMod 10).val = 9 := by decide
  have := h.2 ![0, 0] (by simp) ![0, 9] (by simp) 1
  norm_num [v9] at this

/-- A set that spans half the torus has no short lift: its two shortest ways round disagree. -/
theorem not_isShortLift_half :
    ¬ ∃ f, IsShortLift ({![(0 : ZMod 10), 0], ![5, 0]} : Finset (Fin 2 → ZMod 10)) f := by
  rintro ⟨f, h⟩
  have h5 : ((5 : ZMod 10) - 0).valMinAbs = 5 := by decide
  have h2 := h.2 ![5, 0] (by simp) ![0, 0] (by simp) 0
  rw [h.sub_eq (by simp) (by simp) 0,
    show (![(5 : ZMod 10), 0] 0 - ![(0 : ZMod 10), 0] 0).valMinAbs = 5 from h5] at h2
  norm_num at h2

/-- The bound `3 R < L` is sharp: round a cycle of three sites no lift is short, though any two of
them are neighbours. -/
theorem not_isShortLift_round :
    let X : Finset (Fin 2 → ZMod 3) := {![0, 0], ![1, 0], ![2, 0]}
    (∀ x ∈ X, ∀ y ∈ X, torusDist x y ≤ 1) ∧ ¬ ∃ f, IsShortLift X f := by
  intro X
  refine ⟨by decide, ?_⟩
  rintro ⟨f, h⟩
  have e : ∀ a b : ZMod 3, ∀ _ : ![a, 0] ∈ X, ∀ _ : ![b, 0] ∈ X,
      f ![a, 0] 0 - f ![b, 0] 0 = (a - b).valMinAbs := fun a b ha hb => h.sub_eq ha hb 0
  have e1 := e 0 1 (by simp [X]) (by simp [X])
  have e2 := e 1 2 (by simp [X]) (by simp [X])
  have e3 := e 2 0 (by simp [X]) (by simp [X])
  rw [show ((0 : ZMod 3) - 1).valMinAbs = -1 by decide] at e1
  rw [show ((1 : ZMod 3) - 2).valMinAbs = -1 by decide] at e2
  rw [show ((2 : ZMod 3) - 0).valMinAbs = -1 by decide] at e3
  omega

/-- A set short of half the torus has a short lift. -/
theorem isShortLift_wide :
    IsShortLift {![(0 : ZMod 10), 0], ![4, 0]} (fun x => ![(x 0).valMinAbs, (x 1).valMinAbs]) := by
  have h4 : (4 : ZMod 10).valMinAbs = 4 := by decide
  refine ⟨fun x _ => funext fun k => by fin_cases k <;> simp, fun x hx y hy k => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> fin_cases k <;> simp [h4]

/-- One site is lifted by every representative and by nothing else. -/
theorem isShortLift_single :
    IsShortLift ({0} : Finset (Fin 2 → ZMod 3)) (fun _ _ => 3) ∧
      ¬ IsShortLift ({0} : Finset (Fin 2 → ZMod 3)) (fun _ _ => 1) := by
  refine ⟨⟨fun x hx => ?_, fun x _ y _ k => by norm_num⟩, fun h => ?_⟩
  · simp only [Finset.mem_singleton] at hx
    subst hx
    funext k
    simp [show (3 : ZMod 3) = 0 by decide]
  · have := congrFun (h.1 0 (Finset.mem_singleton_self 0)) 0
    simp at this

/-! ### Lifts of bounded range -/

/-- In the `ℓ∞` distance each coordinate is bounded. -/
theorem isLift_top_iff {R : ℝ} {X : Finset (Fin 2 → ZMod L)}
    {f : (Fin 2 → ZMod L) → Fin 2 → ℤ} :
    IsLift ⊤ R X f ↔ (∀ x ∈ X, (fun k => (f x k : ZMod L)) = x) ∧
      ∀ x ∈ X, ∀ y ∈ X, ∀ k, ((|f x k - f y k| : ℤ) : ℝ) ≤ R := by
  refine and_congr_right fun _ => forall₄_congr fun x _ y _ => ?_
  rw [PiLp.norm_toLp, pi_norm_le_iff_of_nonempty]
  exact forall_congr' fun k => by simp [Real.norm_eq_abs]

/-- With `p = 1` the range is measured as in the source, by `|Δx| + |Δy|`. -/
theorem isLift_one_iff {R : ℝ} {X : Finset (Fin 2 → ZMod L)}
    {f : (Fin 2 → ZMod L) → Fin 2 → ℤ} :
    IsLift 1 R X f ↔ (∀ x ∈ X, (fun k => (f x k : ZMod L)) = x) ∧
      ∀ x ∈ X, ∀ y ∈ X, ((|f x 0 - f y 0| + |f x 1 - f y 1| : ℤ) : ℝ) ≤ R := by
  refine and_congr_right fun _ => forall₄_congr fun x _ y _ => ?_
  rw [PiLp.norm_eq_sum (by simp)]
  simp [Fin.sum_univ_two, Real.norm_eq_abs]

/-- With `2 R < L` a lift of range `R` is a short lift, in every distance. -/
theorem isShortLift_of_isLift (p : ENNReal) [Fact (1 ≤ p)] {R : ℝ} (hR : 2 * R < L)
    {X : Finset (Fin 2 → ZMod L)} {f : (Fin 2 → ZMod L) → Fin 2 → ℤ} (hf : IsLift p R X f) :
    IsShortLift X f :=
  isShortLift_of_abs_le hR hf.1 fun x hx y hy k => by
    have hk := (PiLp.norm_apply_le
      (WithLp.toLp p (fun k => ((f x k - f y k : ℤ) : ℝ))) k).trans (hf.2 x hx y hy)
    simpa [Real.norm_eq_abs] using hk

/-- On a torus of size `L > 3 R` a set has `ℓ∞` diameter at most `R` exactly when it has a lift of
range `R`. -/
theorem diam_le_iff_exists_isLift [NeZero L] {R : ℕ} (hL : 3 * R < L)
    {X : Finset (Fin 2 → ZMod L)} :
    (∀ x ∈ X, ∀ y ∈ X, torusDist x y ≤ R) ↔ ∃ f, IsLift ⊤ R X f := by
  rw [diam_le_iff_exists_shortLift hL]
  refine exists_congr fun f => ⟨fun h => isLift_top_iff.2 ⟨h.1.1, fun x hx y hy k => ?_⟩,
    fun h => ⟨isShortLift_of_isLift ⊤ ?_ h, fun x hx y hy k => ?_⟩⟩
  · exact_mod_cast h.2 x hx y hy k
  · exact_mod_cast (by omega : 2 * R < L)
  · exact_mod_cast (isLift_top_iff.1 h).2 x hx y hy k

/-- In the source's distance a set has diameter at most `R` exactly when it has a lift of range
`R`. -/
theorem taxiDist_le_iff_exists_isLift [NeZero L] {R : ℕ} (hL : 3 * R < L)
    {X : Finset (Fin 2 → ZMod L)} :
    (∀ x ∈ X, ∀ y ∈ X, taxiDist x y ≤ R) ↔ ∃ f, IsLift 1 R X f := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨f, hf, hR⟩ := exists_isShortLift_taxi hL h
    exact ⟨f, isLift_one_iff.2 ⟨hf.1, fun x hx y hy => by exact_mod_cast hR x hx y hy⟩⟩
  · rintro ⟨f, hf⟩ x hx y hy
    have hs := isShortLift_of_isLift 1 (by exact_mod_cast (by omega : 2 * R < L)) hf
    have h : |f x 0 - f y 0| + |f x 1 - f y 1| ≤ (R : ℤ) := by
      exact_mod_cast (isLift_one_iff.1 hf).2 x hx y hy
    rw [hs.sub_eq hx hy 0, hs.sub_eq hx hy 1, Int.abs_eq_natAbs, Int.abs_eq_natAbs] at h
    simp only [taxiDist, Fin.sum_univ_two]
    exact_mod_cast h

/-- A diagonal step has range one in the `ℓ∞` distance and range two in the source's. -/
theorem isLift_diagonal :
    let X : Finset (Fin 2 → ZMod 10) := {![0, 0], ![1, 1]}
    let f : (Fin 2 → ZMod 10) → Fin 2 → ℤ := fun x => ![(x 0).valMinAbs, (x 1).valMinAbs]
    IsLift ⊤ 1 X f ∧ ¬ IsLift 1 1 X f ∧ IsLift 1 2 X f := by
  intro X f
  have h1 : (1 : ZMod 10).valMinAbs = 1 := by decide
  have hf : ∀ x ∈ X, (fun k => (f x k : ZMod 10)) = x := fun x _ =>
    funext fun k => by fin_cases k <;> simp [f]
  refine ⟨isLift_top_iff.2 ⟨hf, fun x hx y hy k => ?_⟩, fun h => ?_,
    isLift_one_iff.2 ⟨hf, fun x hx y hy => ?_⟩⟩
  · simp only [X, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> fin_cases k <;> simp [f, h1]
  · have := (isLift_one_iff.1 h).2 ![0, 0] (by simp [X]) ![1, 1] (by simp [X])
    norm_num [f, h1] at this
  · simp only [X, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num [f, h1]

/-- Across the seam a pair of neighbours is lifted past the edge, not by its own coordinates. -/
theorem isLift_seam :
    IsLift ⊤ 1 {![(0 : ZMod 10), 0], ![9, 0]} (fun x => ![(x 0).valMinAbs, (x 1).valMinAbs]) ∧
      ¬ IsLift ⊤ 1 {![(0 : ZMod 10), 0], ![9, 0]} (fun x => ![((x 0).val : ℤ), (x 1).val]) := by
  have h9 : (9 : ZMod 10).valMinAbs = -1 := by decide
  have v9 : (9 : ZMod 10).val = 9 := by decide
  refine ⟨isLift_top_iff.2 ⟨fun x _ => funext fun k => by fin_cases k <;> simp, ?_⟩, fun h => ?_⟩
  · intro x hx y hy k
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> fin_cases k <;> simp [h9]
  · have := (isLift_top_iff.1 h).2 ![0, 0] (by simp) ![9, 0] (by simp) 0
    norm_num [v9] at this

/-- The range bounds both coordinates. -/
theorem not_isLift_second :
    ¬ IsLift ⊤ 1 {![(0 : ZMod 10), 0], ![0, 3]} (fun x => ![(x 0).valMinAbs, (x 1).valMinAbs]) := by
  intro h
  have h3 : (3 : ZMod 10).valMinAbs = 3 := by decide
  have := (isLift_top_iff.1 h).2 ![0, 0] (by simp) ![0, 3] (by simp) 1
  norm_num [h3] at this

/-- One site is lifted with any range by every representative and by nothing else. -/
theorem isLift_single :
    IsLift ⊤ 1 ({0} : Finset (Fin 2 → ZMod 3)) (fun _ _ => 0) ∧
      ¬ IsLift ⊤ 1 ({0} : Finset (Fin 2 → ZMod 3)) (fun _ _ => 1) := by
  refine ⟨isLift_top_iff.2 ⟨fun x hx => ?_, fun x _ y _ k => by norm_num⟩, fun h => ?_⟩
  · simp only [Finset.mem_singleton] at hx
    subst hx
    funext k
    simp
  · have := congrFun (h.1 0 (Finset.mem_singleton_self 0)) 0
    simp at this

/-! ### Gauge transformations by site-dependent phases -/

/-- The operator `exp (i ∑_{x ∈ X} a x nₓ)`. -/
noncomputable def phaseOp (a : (Fin 2 → ZMod L) → ℝ) (X : Finset (Fin 2 → ZMod L)) :
    EuclideanSpace ℂ (Finset (Mode L m)) →L[ℂ] EuclideanSpace ℂ (Finset (Mode L m)) :=
  NormedSpace.exp (∑ x ∈ X, (Complex.I * (a x : ℂ)) • charge (siteModes {x}))

/-- The phase of a set of modes. -/
noncomputable def phase (a : (Fin 2 → ZMod L) → ℝ) (X : Finset (Fin 2 → ZMod L))
    (S : Finset (Mode L m)) : ℝ :=
  ∑ x ∈ X, a x * (S ∩ siteModes {x}).card

/-- The potential of the fluxes `φ j` through the lines `j` of one direction: the total flux of
the lines crossed on the way from the coordinate `0` to `n`, negative for a negative `n`. -/
noncomputable def linePotential (φ : ZMod L → ℝ) (n : ℤ) : ℝ :=
  ∑ j ∈ Finset.Ioc 0 n, φ (j : ZMod L) - ∑ j ∈ Finset.Ioc n 0, φ (j : ZMod L)

/-- The phase that spread fluxes give a lifted site. -/
noncomputable def spreadPhase (θ : Fin 2 → ℝ) (lift : (Fin 2 → ZMod L) → Fin 2 → ℤ)
    (x : Fin 2 → ZMod L) : ℝ :=
  (∑ k, θ k * (lift x k : ℝ)) / L

/-- A site phase multiplies by phases. -/
theorem sitePhase_eq_phaseOp (a : (Fin 2 → ZMod L) → ℝ) (X : Finset (Fin 2 → ZMod L)) :
    sitePhase (m := m) a X = phaseOp a X :=
  congrArg NormedSpace.exp ((Finset.smul_sum (M := ℂ)
    (N := EuclideanSpace ℂ (Finset (Mode L m)) →L[ℂ] EuclideanSpace ℂ (Finset (Mode L m)))).trans
      (Finset.sum_congr rfl fun x _ => (mul_smul (β := EuclideanSpace ℂ (Finset (Mode L m)) →L[ℂ]
        EuclideanSpace ℂ (Finset (Mode L m))) _ _ _).symm))

open scoped Matrix.Norms.L2Operator in
/-- It is diagonal. -/
theorem phaseOp_eq_diagonal (a : (Fin 2 → ZMod L) → ℝ) (X : Finset (Fin 2 → ZMod L)) :
    phaseOp (m := m) a X = Matrix.toEuclideanCLM (𝕜 := ℂ)
      (Matrix.diagonal fun S : Finset (Mode L m) => Complex.exp (Complex.I * phase a X S)) := by
  have hA : (∑ x ∈ X, (Complex.I * (a x : ℂ)) •
      (charge (siteModes {x}) : EuclideanSpace ℂ (Finset (Mode L m)) →L[ℂ]
        EuclideanSpace ℂ (Finset (Mode L m)))) = Matrix.toEuclideanCLM (𝕜 := ℂ)
          (Matrix.diagonal fun T => Complex.I * phase a X T) := by
    refine ext_basis fun T => ?_
    simp only [sum_apply, smul_apply, charge_single, smul_smul, ← Finset.sum_smul]
    ext U
    by_cases hU : U = T <;> simp [Matrix.mulVec_diagonal, phase, hU, Finset.mul_sum, mul_assoc]
  have hc : Continuous (Matrix.toEuclideanCLM (n := Finset (Mode L m)) (𝕜 := ℂ)) :=
    LinearMap.continuous_of_finiteDimensional
      (Matrix.toEuclideanCLM (n := Finset (Mode L m)) (𝕜 := ℂ)).toAlgEquiv.toLinearMap
  let +nondep : NormedAlgebra ℚ (Matrix (Finset (Mode L m)) (Finset (Mode L m)) ℂ) :=
    .restrictScalars ℚ ℂ _
  rw [phaseOp, hA, ← NormedSpace.map_exp _ hc, Matrix.exp_diagonal]
  congr 2
  funext S
  simp [Complex.exp_eq_exp_ℂ]

/-- On a basis vector it is the phase. -/
theorem phaseOp_single (a : (Fin 2 → ZMod L) → ℝ) (X : Finset (Fin 2 → ZMod L))
    (S : Finset (Mode L m)) :
    phaseOp a X (EuclideanSpace.single S 1) =
      Complex.exp (Complex.I * phase a X S) • EuclideanSpace.single S 1 := by
  rw [phaseOp_eq_diagonal]
  ext V
  by_cases hV : V = S <;> simp [Matrix.mulVec_diagonal, hV]

/-- Its adjoint has the opposite phases. -/
theorem star_phaseOp (a : (Fin 2 → ZMod L) → ℝ) (X : Finset (Fin 2 → ZMod L)) :
    star (phaseOp (m := m) a X) = phaseOp (fun x => -a x) X := by
  rw [phaseOp_eq_diagonal, phaseOp_eq_diagonal, ← map_star]
  congr 1
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  congr 1
  funext S
  simp [phase, ← Complex.exp_conj]

/-- Phases add. -/
theorem phaseOp_mul (a b : (Fin 2 → ZMod L) → ℝ) (X : Finset (Fin 2 → ZMod L)) :
    phaseOp (m := m) a X * phaseOp b X = phaseOp (fun x => a x + b x) X := by
  rw [phaseOp_eq_diagonal, phaseOp_eq_diagonal, phaseOp_eq_diagonal, ← map_mul,
    Matrix.diagonal_mul_diagonal]
  congr 2
  funext S
  rw [← Complex.exp_add]
  simp [phase, add_mul, Finset.sum_add_distrib, mul_add]

/-- No phases, no transformation. -/
theorem phaseOp_zero (X : Finset (Fin 2 → ZMod L)) : phaseOp (m := m) (fun _ => 0) X = 1 := by
  refine ext_basis fun S => ?_
  simp [phaseOp_single, phase]

/-- It is unitary. -/
theorem phaseOp_mul_star (a : (Fin 2 → ZMod L) → ℝ) (X : Finset (Fin 2 → ZMod L)) :
    phaseOp (m := m) a X * star (phaseOp a X) = 1 := by
  rw [star_phaseOp, phaseOp_mul]
  simpa using phaseOp_zero (m := m) X

/-- Matrix coefficients of a conjugated operator. -/
theorem phase_conj_apply (a : (Fin 2 → ZMod L) → ℝ) (X : Finset (Fin 2 → ZMod L))
    (A : EuclideanSpace ℂ (Finset (Mode L m)) →L[ℂ] EuclideanSpace ℂ (Finset (Mode L m)))
    (S T : Finset (Mode L m)) :
    (phaseOp (m := m) a X * A * star (phaseOp (m := m) a X)) (EuclideanSpace.single S 1) T =
      Complex.exp (Complex.I * (phase a X T - phase a X S : ℝ)) *
        A (EuclideanSpace.single S 1) T := by
  rw [star_phaseOp, mul_apply_eq_comp, mul_apply_eq_comp, phaseOp_single, map_smul, map_smul,
    phaseOp_eq_diagonal]
  have hn : phase (fun x => -a x) X S = -phase a X S := by simp [phase]
  simp [Matrix.mulVec_diagonal, hn, ← mul_assoc, ← Complex.exp_add, sub_eq_add_neg, mul_add]
  ring_nf
  simp

/-- A site phase is unitary. -/
theorem sitePhase_mul_star (a : (Fin 2 → ZMod L) → ℝ) (X : Finset (Fin 2 → ZMod L)) :
    sitePhase a X * star (sitePhase a X) =
      (1 : EuclideanSpace ℂ (Finset (Mode L m)) →L[ℂ] EuclideanSpace ℂ (Finset (Mode L m))) := by
  rw [sitePhase_eq_phaseOp]
  exact phaseOp_mul_star _ _

/-- A charge-conserving term keeps the charge of its sites. -/
theorem coeff_eq_zero {X : Finset (Fin 2 → ZMod L)}
    {A : EuclideanSpace ℂ (Finset (Mode L m)) →L[ℂ] EuclideanSpace ℂ (Finset (Mode L m))}
    (hA : IsChargeConservingTerm X A) {S T : Finset (Mode L m)}
    (h : (S ∩ siteModes X).card ≠ (T ∩ siteModes X).card) :
    A (EuclideanSpace.single S 1) T = 0 := by
  have := congrArg (fun B : EuclideanSpace ℂ (Finset (Mode L m)) →L[ℂ]
    EuclideanSpace ℂ (Finset (Mode L m)) => B (EuclideanSpace.single S 1) T) hA.2.2.eq
  have hd : ∀ (v : EuclideanSpace ℂ (Finset (Mode L m))),
      charge (siteModes X) v T = ((T ∩ siteModes X).card : ℂ) * v T := by
    intro v
    conv_lhs => rw [← (EuclideanSpace.basisFun (Finset (Mode L m)) ℂ).sum_repr v]
    simp [map_sum, charge_single, Pi.single_apply, mul_comm]
  simp only [mul_apply_eq_comp, hd, charge_single, map_smul, PiLp.smul_apply, smul_eq_mul] at this
  by_contra hne
  exact h (Nat.cast_injective (mul_right_cancel₀ hne this).symm)

/-- Phases that differ by a constant on the sites of a term twist it alike. -/
theorem phase_conj_congr {X : Finset (Fin 2 → ZMod L)}
    {A : EuclideanSpace ℂ (Finset (Mode L m)) →L[ℂ] EuclideanSpace ℂ (Finset (Mode L m))}
    (hA : IsChargeConservingTerm X A) {a b : (Fin 2 → ZMod L) → ℝ} {c : ℝ}
    (h : ∀ x ∈ X, a x = b x + c) :
    phaseOp a X * A * star (phaseOp a X) = phaseOp b X * A * star (phaseOp b X) := by
  refine ext_basis fun S => PiLp.ext fun T => ?_
  rw [phase_conj_apply, phase_conj_apply]
  by_cases hc : (S ∩ siteModes X).card = (T ∩ siteModes X).card
  · have key : ∀ U : Finset (Mode L m),
        phase a X U = phase b X U + c * ((U ∩ siteModes X).card : ℝ) := by
      intro U
      rw [← sum_card_inter X U, Nat.cast_sum, Finset.mul_sum, phase, phase, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x hx => by rw [h x hx]; ring
    rw [key S, key T, hc]
    ring_nf
  · simp [coeff_eq_zero hA hc]

/-- Only the phases at the sites of a term act on it. -/
theorem phase_conj_univ [NeZero L] {X : Finset (Fin 2 → ZMod L)}
    {A : EuclideanSpace ℂ (Finset (Mode L m)) →L[ℂ] EuclideanSpace ℂ (Finset (Mode L m))}
    (hA : A ∈ operatorsOn (siteModes X)) (a : (Fin 2 → ZMod L) → ℝ) :
    phaseOp a Finset.univ * A * star (phaseOp a Finset.univ) =
      phaseOp a X * A * star (phaseOp a X) := by
  refine ext_basis fun S => PiLp.ext fun T => ?_
  rw [phase_conj_apply, phase_conj_apply]
  by_cases h0 : A (EuclideanSpace.single S 1) T = 0
  · rw [h0]; simp
  have hout : ∀ p : Mode L m, p ∉ siteModes X → (p ∈ S ↔ p ∈ T) := by
    intro p hp
    have hc : Commute (charge {p}) A := by
      rw [charge, Finset.sum_singleton]
      exact commute_numberOp hp hA
    have := congrArg (fun B : EuclideanSpace ℂ (Finset (Mode L m)) →L[ℂ]
      EuclideanSpace ℂ (Finset (Mode L m)) => B (EuclideanSpace.single S 1) T) hc.eq
    have hd : ∀ (v : EuclideanSpace ℂ (Finset (Mode L m))),
        charge {p} v T = ((T ∩ {p}).card : ℂ) * v T := by
      intro v
      conv_lhs => rw [← (EuclideanSpace.basisFun (Finset (Mode L m)) ℂ).sum_repr v]
      simp [map_sum, charge_single, Pi.single_apply, mul_comm]
    simp only [mul_apply_eq_comp, hd, charge_single, map_smul, PiLp.smul_apply,
      smul_eq_mul] at this
    have h1 := Nat.cast_injective (mul_right_cancel₀ h0 this)
    by_cases hS : p ∈ S <;> by_cases hT : p ∈ T <;> simp [hS, hT] at h1 ⊢
  have hsite : ∀ x, x ∉ X → (T ∩ siteModes {x}) = (S ∩ siteModes {x}) := by
    intro x hx
    ext p
    simp only [Finset.mem_inter, and_congr_left_iff]
    intro hp
    exact (hout p (by simp [siteModes] at hp ⊢; rwa [hp])).symm
  have key : ∀ U : Finset (Mode L m), phase a Finset.univ U =
      phase a X U + ∑ x ∈ Xᶜ, a x * (U ∩ siteModes {x}).card := fun U =>
    (Finset.sum_add_sum_compl X _).symm
  have hrest : ∑ x ∈ Xᶜ, a x * ((T ∩ siteModes {x}).card : ℝ) =
      ∑ x ∈ Xᶜ, a x * ((S ∩ siteModes {x}).card : ℝ) :=
    Finset.sum_congr rfl fun x hx => by rw [hsite x (Finset.mem_compl.1 hx)]
  rw [key S, key T, hrest, add_sub_add_right_eq_sub]

/-! ### Potentials of fluxes at lines -/

/-- No line is crossed on an empty way. -/
theorem linePotential_zero (φ : ZMod L → ℝ) : linePotential φ 0 = 0 := by simp [linePotential]

/-- Crossing the line `n + 1` adds its flux. -/
theorem linePotential_succ (φ : ZMod L → ℝ) (n : ℤ) :
    linePotential φ (n + 1) = linePotential φ n + φ ((n + 1 : ℤ) : ZMod L) := by
  rcases le_or_gt 0 n with hn | hn
  · have h1 : Finset.Ioc 0 (n + 1) = insert (n + 1) (Finset.Ioc 0 n) := by
      ext j; simp; omega
    simp only [linePotential, Finset.Ioc_eq_empty (show ¬ n < 0 by omega),
      Finset.Ioc_eq_empty (show ¬ n + 1 < 0 by omega), Finset.sum_empty, sub_zero, h1]
    rw [Finset.sum_insert (by simp), add_comm]
  · have h1 : Finset.Ioc n 0 = insert (n + 1) (Finset.Ioc (n + 1) 0) := by
      ext j; simp; omega
    simp only [linePotential, Finset.Ioc_eq_empty (show ¬ 0 < n by omega),
      Finset.Ioc_eq_empty (show ¬ 0 < n + 1 by omega), Finset.sum_empty, zero_sub, h1]
    rw [Finset.sum_insert (by simp)]
    ring

/-- The potential is the only function with these increments that vanishes at `0`. -/
theorem linePotential_eq (φ : ZMod L → ℝ) {G : ℤ → ℝ} (h0 : G 0 = 0)
    (hs : ∀ n : ℤ, G (n + 1) = G n + φ ((n + 1 : ℤ) : ZMod L)) (n : ℤ) :
    linePotential φ n = G n := by
  induction n using Int.induction_on with
  | zero => rw [linePotential_zero, h0]
  | succ i ih => rw [linePotential_succ, ih, hs]
  | pred i ih =>
    have h1 := linePotential_succ φ (-(i : ℤ) - 1)
    have h2 := hs (-(i : ℤ) - 1)
    rw [sub_add_cancel] at h1 h2
    linarith

/-- A translation by a multiple of the size shifts the potential by a constant. -/
theorem linePotential_translate (φ : ZMod L → ℝ) {d : ℤ} (hd : (L : ℤ) ∣ d) (n : ℤ) :
    linePotential φ (n + d) = linePotential φ n + linePotential φ d := by
  have h := linePotential_eq φ (G := fun n => linePotential φ (n + d) - linePotential φ d)
    (by simp) (fun n => by
      show linePotential φ (n + 1 + d) - _ = linePotential φ (n + d) - _ + _
      have hcast : ((n + d + 1 : ℤ) : ZMod L) = ((n + 1 : ℤ) : ZMod L) := by
        push_cast
        rw [(ZMod.intCast_zmod_eq_zero_iff_dvd d L).2 hd]
        ring
      rw [add_right_comm, linePotential_succ, hcast]
      ring) n
  linarith

/-- Round the cycle every line is crossed once. -/
theorem linePotential_size [NeZero L] (φ : ZMod L → ℝ) : linePotential φ L = ∑ j, φ j := by
  rw [linePotential, Finset.Ioc_eq_empty (show ¬ (L : ℤ) < 0 by omega), Finset.sum_empty, sub_zero]
  refine Finset.sum_bij (fun j _ => (j : ZMod L)) (fun _ _ => Finset.mem_univ _) ?_ ?_ fun _ _ => rfl
  · intro a ha b hb hab
    simp only [Finset.mem_Ioc] at ha hb
    have := Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_eq_intCast_iff_dvd_sub a b L).1 hab)
      (by rw [abs_lt]; omega)
    omega
  · intro b _
    refine ⟨if b.val = 0 then (L : ℤ) else (b.val : ℤ), ?_, ?_⟩
    · have := b.val_lt
      simp only [Finset.mem_Ioc]
      split_ifs <;> omega
    · split_ifs with hb
      · simp [(ZMod.val_eq_zero b).1 hb]
      · simp

/-- Round the cycle `c` times the total flux is crossed `c` times. -/
theorem linePotential_mul_size [NeZero L] (φ : ZMod L → ℝ) (c : ℤ) :
    linePotential φ ((L : ℤ) * c) = c * ∑ j, φ j := by
  induction c using Int.induction_on with
  | zero => simp [linePotential_zero]
  | succ i ih =>
    rw [mul_add, mul_one, linePotential_translate _ (dvd_refl _), linePotential_size, ih]
    push_cast
    ring
  | pred i ih =>
    have h1 := linePotential_translate φ (dvd_refl (L : ℤ)) ((L : ℤ) * (-(i : ℤ) - 1))
    rw [show (L : ℤ) * (-(i : ℤ) - 1) + L = L * -(i : ℤ) by ring, linePotential_size, ih] at h1
    push_cast at h1 ⊢
    linarith

/-- Matrix coefficients of a term conjugated by a site phase. -/
theorem sitePhase_conj_apply (a : (Fin 2 → ZMod L) → ℝ) (X : Finset (Fin 2 → ZMod L))
    (A : EuclideanSpace ℂ (Finset (Mode L m)) →L[ℂ] EuclideanSpace ℂ (Finset (Mode L m)))
    (S T : Finset (Mode L m)) :
    (sitePhase (m := m) a X * A * star (sitePhase (m := m) a X)) (EuclideanSpace.single S 1) T =
      Complex.exp (Complex.I * (phase a X T - phase a X S : ℝ)) *
        A (EuclideanSpace.single S 1) T := by
  rw [sitePhase_eq_phaseOp]
  exact phase_conj_apply _ _ _ _ _

/-! ### The twisted Hamiltonian -/

/-- Without flux nothing is twisted. -/
theorem spread_zero [NeZero L]
    (h : Finset (Fin 2 → ZMod L) →
      EuclideanSpace ℂ (Finset (Mode L m)) →L[ℂ] EuclideanSpace ℂ (Finset (Mode L m))) :
    spreadTwistedHamiltonian h 0 = ∑ X, h X :=
  spreadTwistedHamiltonian_zero h

/-- Any two short lifts twist a term alike, so the lift chosen in the definition does not matter. -/
theorem spread_conj_eq {X : Finset (Fin 2 → ZMod L)}
    {A : EuclideanSpace ℂ (Finset (Mode L m)) →L[ℂ] EuclideanSpace ℂ (Finset (Mode L m))}
    (hA : IsChargeConservingTerm X A)
    {f g : (Fin 2 → ZMod L) → Fin 2 → ℤ} (hf : IsShortLift X f) (hg : IsShortLift X g)
    (θ : Fin 2 → ℝ) :
    sitePhase (spreadPhase θ f) X * A * star (sitePhase (spreadPhase θ f) X) =
      sitePhase (spreadPhase θ g) X * A * star (sitePhase (spreadPhase θ g) X) := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, h₀⟩
  · simp [sitePhase]
  refine sitePhase_conj_congr hA.2.2 (c := spreadPhase θ f x₀ - spreadPhase θ g x₀) fun x hx => ?_
  have hfg : ∀ k, (f x k : ℝ) = g x k + ((f x₀ k : ℝ) - g x₀ k) := fun k => by
    have h1 := hf.sub_eq hx h₀ k
    have h2 := hg.sub_eq hx h₀ k
    exact_mod_cast show f x k = g x k + (f x₀ k - g x₀ k) by omega
  simp only [spreadPhase, hfg, Fin.sum_univ_two]
  ring

/-- In the setting the twisted Hamiltonian may be read on any short lifts of the sets. -/
theorem spread_eq [NeZero L]
    {h : Finset (Fin 2 → ZMod L) →
      EuclideanSpace ℂ (Finset (Mode L m)) →L[ℂ] EuclideanSpace ℂ (Finset (Mode L m))}
    (hh : ∀ X, h X ≠ 0 → IsChargeConservingTerm X (h X))
    {f : Finset (Fin 2 → ZMod L) → (Fin 2 → ZMod L) → Fin 2 → ℤ}
    (hf : ∀ X, h X ≠ 0 → IsShortLift X (f X)) (θ : Fin 2 → ℝ) :
    spreadTwistedHamiltonian h θ =
      ∑ X, sitePhase (spreadPhase θ (f X)) X * h X *
        star (sitePhase (spreadPhase θ (f X)) X) := by
  refine Finset.sum_congr rfl fun X _ => ?_
  by_cases h0 : h X = 0
  · simp [h0]
  · have hd : (∃ g, IsShortLift X g) ∧ IsChargeConservingTerm X (h X) :=
      ⟨⟨_, hf X h0⟩, hh X h0⟩
    rw [dif_pos hd]
    exact twistTerm_eq hd (hf X h0) θ

/-- Outside the setting, on a set without a short lift or for a term that does not conserve the
charge, nothing is twisted. -/
theorem spread_outside [NeZero L]
    {h : Finset (Fin 2 → ZMod L) →
      EuclideanSpace ℂ (Finset (Mode L m)) →L[ℂ] EuclideanSpace ℂ (Finset (Mode L m))}
    (ho : ∀ X, h X = 0 ∨ (¬ ∃ f, IsShortLift X f) ∨ ¬ IsChargeConservingTerm X (h X))
    (θ : Fin 2 → ℝ) : spreadTwistedHamiltonian h θ = ∑ X, h X := by
  refine Finset.sum_congr rfl fun X _ => ?_
  rcases ho X with h0 | h0
  · simp [h0]
  · exact dif_neg fun hd => h0.elim (· hd.1) (· hd.2)

/-! ### The source's twists -/

/-- The phases of the half-torus twist. -/
theorem halfTwist_eq [NeZero L] (k : Fin 2) (α : ℝ)
    (A : EuclideanSpace ℂ (Finset (Mode L m)) →L[ℂ] EuclideanSpace ℂ (Finset (Mode L m))) :
    halfTwist k α A =
      phaseOp (fun x => if coordinate x k ≤ L / 2 then α else 0) Finset.univ * A *
        star (phaseOp (fun x => if coordinate x k ≤ L / 2 then α else 0) Finset.univ) := by
  have h : ∀ β : ℝ, NormedSpace.exp ((Complex.I * (β : ℂ)) •
      charge (siteModes {x | coordinate x k ≤ L / 2} : Finset (Mode L m))) =
        phaseOp (fun x => if coordinate x k ≤ L / 2 then β else 0) Finset.univ := by
    intro β
    rw [phaseOp, charge_siteModes_eq_sum, Finset.smul_sum, Finset.sum_filter]
    refine congrArg NormedSpace.exp (Finset.sum_congr rfl fun x _ => ?_)
    split_ifs
    · rfl
    · simp only [Complex.ofReal_zero, mul_zero]; exact (zero_smul ℂ _).symm
  have e : (-(Complex.I * (α : ℂ))) •
      charge (siteModes {x | coordinate x k ≤ L / 2} : Finset (Mode L m)) =
        -((Complex.I * (α : ℂ)) • charge (siteModes {x | coordinate x k ≤ L / 2})) :=
    neg_smul (R := ℂ) (M := EuclideanSpace ℂ (Finset (Mode L m)) →L[ℂ]
      EuclideanSpace ℂ (Finset (Mode L m))) _ _
  have h2 := h (-α)
  rw [Complex.ofReal_neg, mul_neg, e] at h2
  rw [halfTwist, h, h2, star_phaseOp]
  congr 2
  funext x
  split_ifs <;> simp

/-- With a whole range the angle is decided by whole numbers. -/
theorem twistAngle_natCast (R : ℕ) (X : Finset (Fin 2 → ZMod L)) (k : Fin 2) (θ φ : ℝ) :
    twistAngle (R : ℝ) X k θ φ =
      if ∃ s ∈ X, ((coordinate s k : ℤ) - 1).natAbs < R then θ
      else if ∃ s ∈ X, (2 * (coordinate s k : ℤ) - L - 2).natAbs < 2 * R then -φ else 0 := by
  have h1 : ∀ c : ℕ, |(c : ℝ) - 1| < (R : ℝ) ↔ ((c : ℤ) - 1).natAbs < R := fun c => by
    rw [← Int.ofNat_lt, Int.natCast_natAbs, ← Int.cast_lt (R := ℝ), Int.cast_abs]
    simp
  have h2 : ∀ c : ℕ, |(c : ℝ) - ((L : ℝ) / 2 + 1)| < (R : ℝ) ↔
      (2 * (c : ℤ) - L - 2).natAbs < 2 * R := fun c => by
    rw [← Int.ofNat_lt, Int.natCast_natAbs, ← Int.cast_lt (R := ℝ), Int.cast_abs]
    push_cast
    rw [show 2 * (c : ℝ) - L - 2 = 2 * ((c : ℝ) - ((L : ℝ) / 2 + 1)) by ring, abs_mul,
      abs_two, mul_lt_mul_iff_right₀ two_pos]
  unfold twistAngle
  simp only [h1, h2]

/-- Composed, the twists of the two directions add their phases. -/
theorem halfTwist_halfTwist [NeZero L] (a b : ℝ)
    (A : EuclideanSpace ℂ (Finset (Mode L m)) →L[ℂ] EuclideanSpace ℂ (Finset (Mode L m))) :
    halfTwist 0 a (halfTwist 1 b A) =
      phaseOp (fun x => (if coordinate x 0 ≤ L / 2 then a else 0) +
          (if coordinate x 1 ≤ L / 2 then b else 0)) Finset.univ * A *
        star (phaseOp (fun x => (if coordinate x 0 ≤ L / 2 then a else 0) +
          (if coordinate x 1 ≤ L / 2 then b else 0)) Finset.univ) := by
  rw [halfTwist_eq, halfTwist_eq, ← phaseOp_mul, star_mul]
  simp only [mul_assoc]

/-- The potential of the flux `θ` at the line `1` and `φ` at the line `L / 2 + 1`. -/
theorem linePotential_source (hL : 2 ≤ L) (θ φ : ℝ) (n : ℤ) :
    linePotential (Pi.single (1 : ZMod L) θ + Pi.single ((L / 2 + 1 : ℕ) : ZMod L) φ) n =
      (θ + φ) * (((n - 1) / L : ℤ) + 1) -
        (if ((n - 1) % L).toNat + 1 ≤ L / 2 then φ else 0) := by
  have : NeZero L := ⟨by omega⟩
  have hm1 : ((-1 : ℤ) / L) = -1 ∧ ((-1 : ℤ) % L) = (L : ℤ) - 1 := by
    rw [Int.ediv_emod_unique (by omega)]
    omega
  refine linePotential_eq _ (G := fun n : ℤ => (θ + φ) * (((n - 1) / L : ℤ) + 1) -
    (if ((n - 1) % L).toNat + 1 ≤ L / 2 then φ else 0)) ?_ (fun n => ?_) n
  · simp only [zero_sub, hm1.1, hm1.2]
    rw [if_neg (by omega)]
    simp
  · have hq := Int.emod_add_mul_ediv (n - 1) L
    have hr0 := Int.emod_nonneg (n - 1) (show (L : ℤ) ≠ 0 by omega)
    have hr1 := Int.emod_lt_of_pos (n - 1) (show (0 : ℤ) < L by omega)
    set q := (n - 1) / (L : ℤ) with hqdef
    set r := (n - 1) % (L : ℤ) with hrdef
    have hstep : ((n + 1 - 1) / (L : ℤ) = (if r + 1 = L then q + 1 else q)) ∧
        ((n + 1 - 1) % (L : ℤ) = (if r + 1 = L then 0 else r + 1)) := by
      rw [Int.ediv_emod_unique (by omega)]
      split_ifs with hr
      · exact ⟨by rw [mul_add]; omega, le_rfl, by omega⟩
      · exact ⟨by omega, by omega, by omega⟩
    show (θ + φ) * (((n + 1 - 1) / (L : ℤ) : ℤ) + 1) - _ = _
    rw [hstep.1, hstep.2]
    have heq : ∀ t : ℕ, t ≤ L → 1 ≤ t → (((n + 1 : ℤ) : ZMod L) = (t : ZMod L) ↔
        (r + 2 = t ∨ (r + 1 = L ∧ t = 1))) := by
      intro t ht ht1
      rw [show ((t : ZMod L)) = ((t : ℤ) : ZMod L) by simp, ZMod.intCast_eq_intCast_iff_dvd_sub]
      constructor
      · rintro ⟨c, hc⟩
        have hc' : (L : ℤ) * (c + q) = t - r - 2 := by rw [mul_add]; omega
        have : c + q = 0 ∨ c + q = -1 := by
          rcases lt_trichotomy (c + q) 0 with h | h | h
          · right
            by_contra hne
            nlinarith [show c + q ≤ -2 by omega]
          · exact Or.inl h
          · exfalso
            nlinarith
        rcases this with h | h <;> rw [h] at hc' <;> omega
      · rintro (h | ⟨h, h'⟩)
        · exact ⟨-q, by rw [mul_neg]; omega⟩
        · exact ⟨-(q + 1), by rw [mul_neg, mul_add]; omega⟩
    have h1 := heq 1 (by omega) le_rfl
    have h2 := heq (L / 2 + 1) (by omega) (by omega)
    rw [Nat.cast_one] at h1
    simp only [Pi.add_apply, Pi.single_apply, h1, h2]
    by_cases hrL : r + 1 = (L : ℤ)
    · rw [if_pos hrL, if_pos hrL, if_pos (Or.inr ⟨hrL, trivial⟩), if_neg (show ¬ r.toNat + 1 ≤ L / 2 by omega),
        if_pos (show (0 : ℤ).toNat + 1 ≤ L / 2 by omega), if_neg (by omega)]
      push_cast
      ring
    · rw [if_neg hrL, if_neg hrL, if_neg (show ¬ (r + 2 = (1 : ℕ) ∨ _) by omega)]
      by_cases hmid : r + 2 = ((L / 2 + 1 : ℕ) : ℤ)
      · rw [if_pos (show r.toNat + 1 ≤ L / 2 by omega), if_neg (show ¬ (r + 1).toNat + 1 ≤ L / 2 by omega),
          if_pos (Or.inl hmid)]
        ring
      · rw [if_neg (show ¬ (r + 2 = ((L / 2 + 1 : ℕ) : ℤ) ∨ _) by omega)]
        by_cases hle : r.toNat + 1 ≤ L / 2
        · rw [if_pos hle, if_pos (show (r + 1).toNat + 1 ≤ L / 2 by omega)]
          ring
        · rw [if_neg hle, if_neg (show ¬ (r + 1).toNat + 1 ≤ L / 2 by omega)]
          ring

/-- On a term of range `R` the two fluxes act as the source's angle on the half torus. -/
theorem exists_linePotential_source [NeZero L] {R : ℕ} (hR : 1 ≤ R) (hL : 4 * R + 2 ≤ L)
    {X : Finset (Fin 2 → ZMod L)} {f : (Fin 2 → ZMod L) → Fin 2 → ℤ} (hf : IsShortLift X f)
    (hX : ∀ x ∈ X, ∀ y ∈ X, torusDist x y ≤ R) (θ φ : ℝ) (k : Fin 2) :
    ∃ c : ℝ, ∀ x ∈ X,
      linePotential (Pi.single (1 : ZMod L) θ + Pi.single ((L / 2 + 1 : ℕ) : ZMod L) φ) (f x k) =
        (if coordinate x k ≤ L / 2 then twistAngle (R : ℝ) X k θ φ else 0) + c := by
  have hf2 : ∀ x ∈ X, ∀ y ∈ X, |f x k - f y k| ≤ (R : ℤ) := fun x hx y hy =>
    hf.abs_sub_le hx hy (hX x hx y hy) k
  have hpos : ∀ x : Fin 2 → ZMod L, 1 ≤ coordinate x k := fun x => by
    unfold coordinate
    split_ifs <;> omega
  have hcoord : ∀ x ∈ X, ((f x k - 1) % (L : ℤ)).toNat + 1 = coordinate x k := by
    intro x hx
    have hv := (x k).val_lt
    have := hpos x
    have hval : ((f x k - 1) % (L : ℤ)) = ((coordinate x k : ℤ) - 1) := by
      rw [← Int.emod_eq_of_lt (a := (coordinate x k : ℤ) - 1) (b := L)
        (by unfold coordinate; split_ifs <;> omega) (by unfold coordinate; split_ifs <;> omega)]
      refine (ZMod.intCast_eq_intCast_iff' _ _ _).1 ?_
      push_cast
      rw [congrFun (hf.1 x hx) k]
      unfold coordinate
      split_ifs with h0
      · simp [(ZMod.val_eq_zero _).1 h0]
      · simp
    omega
  set q : (Fin 2 → ZMod L) → ℤ := fun x => (f x k - 1) / L with hq
  have hn : ∀ x ∈ X, f x k = q x * L + coordinate x k := by
    intro x hx
    have h1 := Int.emod_add_mul_ediv (f x k - 1) L
    have h2 := Int.emod_nonneg (f x k - 1) (show (L : ℤ) ≠ 0 by omega)
    have h3 := hcoord x hx
    rw [mul_comm] at h1
    simp only [hq]
    omega
  have hpot : ∀ x ∈ X,
      linePotential (Pi.single (1 : ZMod L) θ + Pi.single ((L / 2 + 1 : ℕ) : ZMod L) φ) (f x k) =
        (θ + φ) * ((q x : ℝ) + 1) - (if coordinate x k ≤ L / 2 then φ else 0) := fun x hx => by
    rw [linePotential_source (by omega), hcoord x hx]
  have hsame : ∀ x ∈ X, ∀ y ∈ X, q x = q y ∨
      (q y = q x + 1 ∧ coordinate y k ≤ R ∧ L < coordinate x k + R) ∨
      (q x = q y + 1 ∧ coordinate x k ≤ R ∧ L < coordinate y k + R) := by
    intro x hx y hy
    have hc : ∀ z ∈ X, 1 ≤ coordinate z k ∧ coordinate z k ≤ L := fun z _ => by
      have := (z k).val_lt
      unfold coordinate
      split_ifs <;> omega
    obtain ⟨cx0, cx1⟩ := hc x hx
    obtain ⟨cy0, cy1⟩ := hc y hy
    have hd := hf2 x hx y hy
    rw [abs_le, hn x hx, hn y hy] at hd
    rcases lt_trichotomy (q x) (q y) with h | h | h
    · have h1 : q y = q x + 1 := by nlinarith
      rw [h1, add_mul] at hd
      exact Or.inr (Or.inl ⟨h1, by omega, by omega⟩)
    · exact Or.inl h
    · have h1 : q x = q y + 1 := by nlinarith
      rw [h1, add_mul] at hd
      exact Or.inr (Or.inr ⟨h1, by omega, by omega⟩)
  rw [twistAngle_natCast]
  split_ifs with hA hB
  · obtain ⟨s, hs, hs'⟩ := hA
    refine ⟨(θ + φ) * (q s : ℝ), fun x hx => ?_⟩
    have hd := hf2 x hx s hs
    rw [abs_le, hn x hx, hn s hs] at hd
    rw [hpot x hx]
    rcases hsame x hx s hs with h | ⟨h, hs1, hx1⟩ | ⟨h, hx1, hs1⟩
    · rw [h] at hd ⊢
      rw [if_pos (by omega), if_pos (by omega)]
      ring
    · rw [if_neg (by omega), if_neg (by omega), h]
      push_cast
      ring
    · omega
  · obtain ⟨s, hs, hs'⟩ := hB
    push Not at hA
    refine ⟨(θ + φ) * ((q s : ℝ) + 1), fun x hx => ?_⟩
    have hs1 := hA s hs
    have hx1 := hA x hx
    rw [hpot x hx]
    rcases hsame x hx s hs with h | ⟨-, h, -⟩ | ⟨-, h, -⟩
    · rw [h]
      split_ifs <;> ring
    · have := hpos s
      have := hpos x
      omega
    · have := hpos s
      have := hpos x
      omega
  · push Not at hA hB
    rcases X.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
    · exact ⟨0, fun x hx => absurd hx (Finset.notMem_empty x)⟩
    refine ⟨(θ + φ) * ((q s : ℝ) + 1) - (if coordinate s k ≤ L / 2 then φ else 0), fun x hx => ?_⟩
    have hd := hf2 x hx s hs
    rw [abs_le, hn x hx, hn s hs] at hd
    have hs1 := hA s hs
    have hx1 := hA x hx
    have hs2 := hB s hs
    have hx2 := hB x hx
    rw [hpot x hx]
    rcases hsame x hx s hs with h | ⟨-, h, -⟩ | ⟨-, h, -⟩
    · rw [h] at hd ⊢
      have : coordinate x k ≤ L / 2 ↔ coordinate s k ≤ L / 2 := by omega
      simp only [this]
      split_ifs <;> ring
    · have := hpos s
      have := hpos x
      omega
    · have := hpos s
      have := hpos x
      omega

/-- Under the source's assumptions on the terms, with the range measured by its distance, its
Hamiltonian is the conjugate of the spread one with the same total flux round each cycle, by the
phases `∑ k (V k - t k x k / L)` with `t k` the total flux and `V k` the flux of the lines passed
on the way to the coordinate `x k`. -/
theorem twistedHamiltonian_gauge [NeZero L] {R : ℕ} (hR : 1 ≤ R) (hL : 4 * R + 2 ≤ L)
    {h : Finset (Fin 2 → ZMod L) →
      EuclideanSpace ℂ (Finset (Mode L m)) →L[ℂ] EuclideanSpace ℂ (Finset (Mode L m))}
    (hsrc : ∀ X, IsSelfAdjoint (h X) ∧ h X ∈ operatorsOn (siteModes X) ∧
      Commute (charge (Finset.univ : Finset (Mode L m))) (h X))
    (hdiam : ∀ X, h X ≠ 0 → ∀ x ∈ X, ∀ y ∈ X, taxiDist x y ≤ R) (θx φx θy φy : ℝ) :
    ∃ W : EuclideanSpace ℂ (Finset (Mode L m)) →L[ℂ] EuclideanSpace ℂ (Finset (Mode L m)),
      W * star W = 1 ∧ twistedHamiltonian (R : ℝ) h θx φx θy φy =
        W * spreadTwistedHamiltonian h ![θx + φx, θy + φy] * star W := by
  have hh : ∀ X, IsChargeConservingTerm X (h X) := fun X =>
    ⟨(hsrc X).1, (hsrc X).2.1, (Fermion.commute_charge_iff (hsrc X).2.1).2 (hsrc X).2.2⟩
  have hd : ∀ X, h X ≠ 0 → ∀ x ∈ X, ∀ y ∈ X, torusDist x y ≤ R := fun X hX x hx y hy =>
    (LatticeDynamics.torusDist_le_iff x y R).2 fun k =>
      (Finset.single_le_sum (f := fun j => (x j - y j).valMinAbs.natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ k)).trans (hdiam X hX x hx y hy)
  have hs : ∀ X, ∃ f, h X ≠ 0 → IsShortLift X f := fun X => by
    by_cases h0 : h X = 0
    · exact ⟨fun _ _ => 0, fun h1 => absurd h0 h1⟩
    · exact (exists_isShortLift (by omega : 3 * R < L) (hd X h0)).imp fun f hf _ => hf
  choose f hf using hs
  set t : Fin 2 → ℝ := ![θx + φx, θy + φy] with ht
  set V : Fin 2 → ZMod L → ℝ := ![Pi.single (1 : ZMod L) θx + Pi.single ((L / 2 + 1 : ℕ) : ZMod L) φx,
    Pi.single (1 : ZMod L) θy + Pi.single ((L / 2 + 1 : ℕ) : ZMod L) φy] with hV
  have htot : ∀ k, ∑ j, V k j = t k := fun k => by
    fin_cases k <;> simp [hV, ht, Finset.sum_add_distrib]
  set δ : (Fin 2 → ZMod L) → ℝ := fun x =>
    ∑ k, (linePotential (V k) ((x k).val : ℤ) - t k * ((x k).val : ℝ) / L) with hδ
  refine ⟨phaseOp δ Finset.univ, phaseOp_mul_star _ _, ?_⟩
  rw [spread_eq (fun X _ => hh X) hf, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun X _ => ?_
  by_cases h0 : h X = 0
  · simp [h0, halfTwist]
  obtain ⟨c₀, h₀⟩ := exists_linePotential_source hR hL (hf X h0) (hd X h0) θx φx 0
  obtain ⟨c₁, h₁⟩ := exists_linePotential_source hR hL (hf X h0) (hd X h0) θy φy 1
  rw [halfTwist_halfTwist, sitePhase_eq_phaseOp, phase_conj_univ (hh X).2.1,
    ← phase_conj_univ (hh X).2.1 (spreadPhase t (f X))]
  rw [show phaseOp δ Finset.univ *
      (phaseOp (spreadPhase t (f X)) Finset.univ * h X *
        star (phaseOp (spreadPhase t (f X)) Finset.univ)) * star (phaseOp δ Finset.univ) =
      phaseOp (fun x => δ x + spreadPhase t (f X) x) Finset.univ * h X *
        star (phaseOp (fun x => δ x + spreadPhase t (f X) x) Finset.univ) by
      rw [← phaseOp_mul, star_mul]; simp only [mul_assoc],
    phase_conj_univ (hh X).2.1]
  refine phase_conj_congr (hh X) (c := -(c₀ + c₁)) fun x hx => ?_
  have hstep : ∀ k, linePotential (V k) (f X x k) =
      t k * (f X x k : ℝ) / L + (linePotential (V k) ((x k).val : ℤ) -
        t k * ((x k).val : ℝ) / L) := by
    intro k
    have hdvd : (L : ℤ) ∣ f X x k - ((x k).val : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [congrFun ((hf X h0).1 x hx) k]
    obtain ⟨c, hc⟩ := hdvd
    rw [show f X x k = ((x k).val : ℤ) + (L : ℤ) * c by omega,
      linePotential_translate _ (Dvd.intro c rfl), linePotential_mul_size, htot]
    push_cast
    rw [mul_add, add_div, mul_div_assoc (t k) ((L : ℝ) * c),
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (NeZero.ne L))]
    ring
  have e₀ := h₀ x hx
  have e₁ := h₁ x hx
  have s₀ := hstep 0
  have s₁ := hstep 1
  simp only [hV, Matrix.cons_val_zero, Matrix.cons_val_one] at s₀ s₁
  simp only [hδ, spreadPhase, Fin.sum_univ_two, hV, Matrix.cons_val_zero, Matrix.cons_val_one,
    add_div]
  linarith

/-- Opposite fluxes at the two lines give a Hamiltonian unitarily equivalent to the untwisted
one. -/
theorem twistedHamiltonian_opposite [NeZero L] {R : ℕ} (hR : 1 ≤ R) (hL : 4 * R + 2 ≤ L)
    {h : Finset (Fin 2 → ZMod L) →
      EuclideanSpace ℂ (Finset (Mode L m)) →L[ℂ] EuclideanSpace ℂ (Finset (Mode L m))}
    (hsrc : ∀ X, IsSelfAdjoint (h X) ∧ h X ∈ operatorsOn (siteModes X) ∧
      Commute (charge (Finset.univ : Finset (Mode L m))) (h X))
    (hdiam : ∀ X, h X ≠ 0 → ∀ x ∈ X, ∀ y ∈ X, taxiDist x y ≤ R) (θx θy : ℝ) :
    ∃ W : EuclideanSpace ℂ (Finset (Mode L m)) →L[ℂ] EuclideanSpace ℂ (Finset (Mode L m)),
      W * star W = 1 ∧
        twistedHamiltonian (R : ℝ) h θx (-θx) θy (-θy) = W * (∑ X, h X) * star W := by
  obtain ⟨W, hW, he⟩ := twistedHamiltonian_gauge hR hL hsrc hdiam θx (-θx) θy (-θy)
  rw [show (![θx + -θx, θy + -θy] : Fin 2 → ℝ) = 0 by funext k; fin_cases k <;> simp,
    spread_zero] at he
  exact ⟨W, hW, he⟩

/-- A turn of the flux `θx` by `2 π` changes nothing, whatever the terms and the range. -/
theorem twistedHamiltonian_periodic [NeZero L] (R : ℝ)
    (h : Finset (Fin 2 → ZMod L) →
      EuclideanSpace ℂ (Finset (Mode L m)) →L[ℂ] EuclideanSpace ℂ (Finset (Mode L m)))
    (θx φx θy φy : ℝ) :
    twistedHamiltonian R h (θx + 2 * Real.pi) φx θy φy =
      twistedHamiltonian R h θx φx θy φy := by
  refine Finset.sum_congr rfl fun X _ => ?_
  have key : ∀ a A, halfTwist (m := m) 0 (a + 2 * Real.pi) A = halfTwist (L := L) 0 a A := by
    intro a A
    have hper : phaseOp (L := L) (m := m)
        (fun x => if coordinate x 0 ≤ L / 2 then a + 2 * Real.pi else 0) Finset.univ =
          phaseOp (fun x => if coordinate x 0 ≤ L / 2 then a else 0) Finset.univ := by
      refine ext_basis fun S => ?_
      rw [phaseOp_single, phaseOp_single]
      congr 1
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨(∑ x : Fin 2 → ZMod L,
        if coordinate x 0 ≤ L / 2 then ((S ∩ siteModes {x}).card : ℤ) else 0), ?_⟩
      simp only [phase, Complex.ofReal_sum, Int.cast_sum, Finset.mul_sum, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> push_cast <;> ring
    rw [halfTwist_eq, halfTwist_eq, hper]
  unfold twistAngle
  split_ifs <;> first | rw [key] | rfl

/-- A constant family has no Hall conductance. -/
theorem hallConductance_const {ι : Type*} [Fintype ι]
    (A : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) : hallConductance (fun _ => A) = 0 := by
  simp [hallConductance, lineDeriv]

/-- A family that depends on one flux only has no Hall conductance. -/
theorem hallConductance_of_fst {ι : Type*} [Fintype ι]
    (F : ℝ → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :
    hallConductance (fun θ => F (θ 0)) = 0 := by
  have h0 : deriv (fun _ : ℝ => (groundSpace (F 0)).starProjection) 0 = 0 :=
    (hasDerivAt_const _ _).deriv
  simp [hallConductance, lineDeriv]
  erw [h0]
  simp

/-! ### The two-level family -/

/-- A unit ground state `(1, (θ₀ + i θ₁) / 2)` up to its length. -/
noncomputable def coneVec (θ : Fin 2 → ℝ) : EuclideanSpace ℂ (Fin 2) :=
  !₂[1, ((θ 0 : ℂ) + Complex.I * θ 1) / 2]

/-- The two-level Hamiltonian with ground state along `coneVec θ` at energy zero and gap one. -/
noncomputable def cone (θ : Fin 2 → ℝ) : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  1 - (ℂ ∙ coneVec θ).starProjection

/-- The ground vector is not zero. -/
theorem coneVec_ne (θ : Fin 2 → ℝ) : coneVec θ ≠ 0 := by
  intro h
  simpa [coneVec] using congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) h

/-- The complement of a projection is self-adjoint. -/
theorem isSelfAdjoint_one_sub {ι : Type*} [Fintype ι] (K : Submodule ℂ (EuclideanSpace ℂ ι)) :
    IsSelfAdjoint (1 - K.starProjection) :=
  (IsSelfAdjoint.one _).sub (isSelfAdjoint_starProjection K)

/-- The complement of a projection has levels zero and one only. -/
theorem one_sub_eigenvalue {ι : Type*} [Fintype ι] (K : Submodule ℂ (EuclideanSpace ℂ ι)) {μ : ℝ}
    (h : Module.End.HasEigenvalue ((1 - K.starProjection : EuclideanSpace ℂ ι →L[ℂ]
      EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) (μ : ℂ)) :
    μ = 0 ∨ μ = 1 := by
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  have e1 : v - K.starProjection v = (μ : ℂ) • v := by simpa using hv.apply_eq_smul
  have hP : K.starProjection (K.starProjection v) = K.starProjection v :=
    Submodule.starProjection_eq_self_iff.2 (K.starProjection_apply_mem v)
  have e2 := congrArg K.starProjection e1
  rw [map_sub, hP, sub_self, map_smul] at e2
  rcases smul_eq_zero.1 e2.symm with h' | h'
  · left; exact_mod_cast h'
  · right
    rw [h', sub_zero] at e1
    have : ((μ : ℂ) - 1) • v = 0 := by rw [sub_smul, one_smul, ← e1, sub_self]
    exact_mod_cast sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right hv.2)

/-- Its lowest level is zero. -/
theorem groundEnergy_one_sub {ι : Type*} [Fintype ι] (K : Submodule ℂ (EuclideanSpace ℂ ι))
    (hK : K ≠ ⊥) : groundEnergy (1 - K.starProjection) = 0 := by
  obtain ⟨v, hv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  refine IsLeast.csInf_eq ⟨?_, fun μ hμ => ?_⟩
  · refine Module.End.hasEigenvalue_of_hasEigenvector (x := v)
      ⟨Module.End.mem_eigenspace_iff.2 ?_, hne⟩
    simp [Submodule.starProjection_eq_self_iff.2 hv]
  · rcases one_sub_eigenvalue K hμ with rfl | rfl <;> norm_num

/-- Its ground space is the range of the projection. -/
theorem groundSpace_one_sub {ι : Type*} [Fintype ι] (K : Submodule ℂ (EuclideanSpace ℂ ι))
    (hK : K ≠ ⊥) : groundSpace (1 - K.starProjection) = K := by
  rw [groundSpace, if_pos (isSelfAdjoint_one_sub K), groundEnergy_one_sub K hK]
  ext v
  rw [Module.End.mem_eigenspace_iff]
  simp [sub_eq_zero, eq_comm (a := v), Submodule.starProjection_eq_self_iff]

/-- The projection onto the ground state of the two-level family, written out. -/
theorem cone_projection (θ : Fin 2 → ℝ) :
    (groundSpace (cone θ)).starProjection = ((1 : ℝ) / (1 + (θ 0 ^ 2 + θ 1 ^ 2) / 4)) •
      Matrix.toEuclideanCLM (𝕜 := ℂ) !![1, ((θ 0 : ℂ) - Complex.I * θ 1) / 2;
        ((θ 0 : ℂ) + Complex.I * θ 1) / 2, ((θ 0 ^ 2 + θ 1 ^ 2 : ℝ) : ℂ) / 4] := by
  rw [cone, groundSpace_one_sub _ (by simpa using coneVec_ne θ)]
  refine ContinuousLinearMap.ext fun w => ?_
  rw [Submodule.starProjection_singleton]
  have hn : ((‖coneVec θ‖ ^ 2 : ℝ) : ℂ) = ((1 + (θ 0 ^ 2 + θ 1 ^ 2) / 4 : ℝ) : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [coneVec, Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [show ((RCLike.ofReal (‖coneVec θ‖ ^ 2)) : ℂ) = _ from hn]
  ext k
  fin_cases k <;> simp [coneVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    PiLp.inner_apply, RCLike.inner_apply, Complex.real_smul, map_ofNat] <;> ring_nf <;> simp <;> ring

/-- The Hall conductance of the two-level family is `-1/2`. -/
theorem hallConductance_cone : hallConductance cone = -1 / 2 := by
  have hd : ∀ k : Fin 2, lineDeriv ℝ (fun θ => (groundSpace (cone θ)).starProjection) 0
      (Pi.single k 1) = Matrix.toEuclideanCLM (𝕜 := ℂ)
        (![!![0, 1 / 2; 1 / 2, 0], !![0, -Complex.I / 2; Complex.I / 2, 0]] k) := by
    intro k
    rw [lineDeriv]
    simp only [cone_projection]
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / 4) 0 0 :=
      ((hasDerivAt_pow 2 (0 : ℝ)).div_const 4).congr_deriv (by simp)
    have hsc : HasDerivAt (fun t : ℝ => (1 : ℝ) / (1 + t ^ 2 / 4)) 0 0 :=
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_div (h2.const_add 1) (by norm_num)).congr_deriv
        (by simp)
    have hm : HasDerivAt (fun t : ℝ => Matrix.toEuclideanCLM (𝕜 := ℂ)
        (!![(1 : ℂ), 0; 0, 0]) + t • Matrix.toEuclideanCLM (𝕜 := ℂ)
          (![!![0, 1 / 2; 1 / 2, 0], !![0, -Complex.I / 2; Complex.I / 2, 0]] k) +
        (t ^ 2 / 4) • Matrix.toEuclideanCLM (𝕜 := ℂ) (!![(0 : ℂ), 0; 0, 1]))
        (Matrix.toEuclideanCLM (𝕜 := ℂ)
          (![!![0, 1 / 2; 1 / 2, 0], !![0, -Complex.I / 2; Complex.I / 2, 0]] k)) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).smul_const _).const_add _).fun_add
        (h2.smul_const (Matrix.toEuclideanCLM (𝕜 := ℂ) (!![(0 : ℂ), 0; 0, 1])))).congr_deriv
        (by module)
    refine HasDerivAt.deriv ?_
    convert (hsc.fun_smul hm) using 1
    · funext t
      refine ContinuousLinearMap.ext fun w => PiLp.ext fun i => ?_
      fin_cases k <;> fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.real_smul] <;> ring_nf <;>
          simp
    · module
  have hP : (groundSpace (cone 0)).starProjection =
      Matrix.toEuclideanCLM (𝕜 := ℂ) !![(1 : ℂ), 0; 0, 0] := by
    rw [cone_projection]; simp
  have htr : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 2))
      (Matrix.toEuclideanCLM (𝕜 := ℂ) M : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ]
        EuclideanSpace ℂ (Fin 2)) = M.trace := by
    intro M
    rw [LinearMap.trace_eq_matrix_trace ℂ (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis]
    congr 1
    ext i j
    simp [LinearMap.toMatrix_apply, Matrix.mulVec, dotProduct, PiLp.single_apply]
  rw [hallConductance]
  simp only [hd, hP, ← map_mul, ← map_sub, htr]
  simp [Matrix.trace_fin_two]
  ring_nf
  simp
  norm_num

/-- The source's formula: where a unit vector `ψ θ` spans the ground space and is differentiable
at zero flux, the conductance is `2 Im ⟨∂₁ψ, ∂₀ψ⟩`, a real number. -/
theorem hallConductance_eq_im_inner {ι : Type*} [Fintype ι]
    (H : (Fin 2 → ℝ) → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (ψ : (Fin 2 → ℝ) → EuclideanSpace ℂ ι)
    (hψ : ∀ θ, ‖ψ θ‖ = 1 ∧ groundSpace (H θ) = ℂ ∙ ψ θ) (hd : DifferentiableAt ℝ ψ 0) :
    hallConductance H = ((2 * (inner ℂ (lineDeriv ℝ ψ 0 (Pi.single 1 1))
      (lineDeriv ℝ ψ 0 (Pi.single 0 1))).im : ℝ) : ℂ) := by
  set a := fun k : Fin 2 => lineDeriv ℝ ψ 0 (Pi.single k 1) with ha
  have hone : ∀ θ, inner ℂ (ψ θ) (ψ θ) = 1 := fun θ => by
    simp [inner_self_eq_norm_sq_to_K, (hψ θ).1]
  have hP : ∀ θ, (groundSpace (H θ)).starProjection =
      InnerProductSpace.rankOne ℂ (ψ θ) (ψ θ) := fun θ => ContinuousLinearMap.ext fun w => by
    simp [(hψ θ).2, Submodule.starProjection_unit_singleton ℂ (hψ θ).1]
  let B₀ : EuclideanSpace ℂ ι →ₗ[ℝ] EuclideanSpace ℂ ι →ₗ[ℝ]
      EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
    LinearMap.mk₂ ℝ (fun x y : EuclideanSpace ℂ ι => InnerProductSpace.rankOne ℂ x y)
      (fun x x' y => by ext1 w; simp)
      (fun c x y => by ext1 w; simp [smul_comm c])
      (fun x y y' => by ext1 w; simp)
      (fun c x y => by ext1 w; simp [← Complex.coe_smul])
  let B := B₀.mkContinuous₂ 1 fun x y => by simp [B₀, InnerProductSpace.norm_rankOne]
  have hB : ∀ x y, B x y = InnerProductSpace.rankOne ℂ x y := fun _ _ => rfl
  have hline : ∀ k : Fin 2,
      HasDerivAt (fun t : ℝ => ψ (0 + t • Pi.single k 1)) (a k) 0 := fun k =>
    hd.lineDifferentiableAt.hasLineDerivAt
  have hD : ∀ k : Fin 2, lineDeriv ℝ (fun θ => (groundSpace (H θ)).starProjection) 0
      (Pi.single k 1) = InnerProductSpace.rankOne ℂ (ψ 0) (a k) +
        InnerProductSpace.rankOne ℂ (a k) (ψ 0) := fun k => by
    refine HasDerivAt.deriv ?_
    simp only [hP]
    simpa [hB] using B.hasDerivAt_of_bilinear (fun _ => hline k) (fun _ => hline k)
  have horth : ∀ k, inner ℂ (ψ 0) (a k) + inner ℂ (a k) (ψ 0) = 0 := fun k => by
    have h := (hline k).inner ℂ (hline k)
    simp only [hone, zero_smul, add_zero] at h
    exact h.unique (hasDerivAt_const 0 1)
  have htr : ∀ X : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι,
      LinearMap.trace ℂ (EuclideanSpace ℂ ι)
        ((InnerProductSpace.rankOne ℂ (ψ 0) (ψ 0) * X :
          EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :
          EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) = inner ℂ (ψ 0) (X (ψ 0)) := fun X => by
    rw [ContinuousLinearMap.mul_def, InnerProductSpace.rankOne_comp,
      InnerProductSpace.trace_rankOne, ContinuousLinearMap.adjoint_inner_left]
  show _ = ((2 * (inner ℂ (a 1) (a 0)).im : ℝ) : ℂ)
  rw [hallConductance]
  simp only [hD]
  simp only [hP, htr, sub_apply, add_apply, mul_apply_eq_comp, InnerProductSpace.rankOne_apply,
    map_add, map_smul, inner_sub_right, inner_add_right, inner_smul_right, hone, one_smul, mul_one,
    eq_neg_of_add_eq_zero_left (horth 0), eq_neg_of_add_eq_zero_left (horth 1)]
  have hre := congrArg Complex.re (inner_conj_symm (𝕜 := ℂ) (a 0) (a 1))
  have him := congrArg Complex.im (inner_conj_symm (𝕜 := ℂ) (a 0) (a 1))
  rw [Complex.conj_re] at hre
  rw [Complex.conj_im] at him
  apply Complex.ext <;> simp <;> linarith

/-- The two-level family has a simple lowest level with gap one, and no larger gap. -/
theorem cone_gapped (θ : Fin 2 → ℝ) :
    HasGappedUniqueGround (cone θ) 1 ∧ ¬ HasGappedUniqueGround (cone θ) 2 := by
  have hK : (ℂ ∙ coneVec θ) ≠ ⊥ := by simpa using coneVec_ne θ
  refine ⟨⟨one_pos, ?_, fun μ hμ hne => ?_⟩, fun h => ?_⟩
  · rw [cone, groundSpace_one_sub _ hK, finrank_span_singleton (coneVec_ne θ)]
  · rw [cone, groundEnergy_one_sub _ hK] at hne ⊢
    rcases one_sub_eigenvalue _ hμ with rfl | rfl
    · exact absurd rfl hne
    · norm_num
  · have hlt : (ℂ ∙ coneVec θ) ≠ ⊤ := by
      intro ht
      have := congrArg (fun K : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) => Module.finrank ℂ K) ht
      simp [finrank_span_singleton (coneVec_ne θ)] at this
    obtain ⟨w, hw, hwne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (mt Submodule.orthogonal_eq_bot_iff.1 hlt)
    have := h.2.2 1 (Module.End.hasEigenvalue_of_hasEigenvector (x := w)
      ⟨Module.End.mem_eigenspace_iff.2 (by
        simp [cone, (Submodule.starProjection_apply_eq_zero_iff _).2 hw]), hwne⟩)
      (by rw [cone, groundEnergy_one_sub _ hK]; norm_num)
    rw [cone, groundEnergy_one_sub _ hK] at this
    norm_num at this

/-- A degenerate lowest level fails the condition. -/
theorem not_gapped_zero (Δ : ℝ) :
    ¬ HasGappedUniqueGround (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) Δ := by
  intro h
  have e : (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      1 - (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 2))).starProjection := by
    ext v k; simp [Submodule.starProjection_eq_self_iff.2 (Submodule.mem_top (x := v))]
  have := h.2.1
  rw [e, groundSpace_one_sub _ top_ne_bot] at this
  simp at this

/-- The gap must be positive. -/
theorem not_gapped_nonpos (θ : Fin 2 → ℝ) :
    ¬ HasGappedUniqueGround (cone θ) 0 ∧ ¬ HasGappedUniqueGround (cone θ) (-1) :=
  ⟨fun h => lt_irrefl _ h.1, fun h => by linarith [h.1]⟩

/-- A smaller positive gap is a gap too. -/
theorem gapped_mono {ι : Type*} [Fintype ι] {H : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι}
    {Δ Δ' : ℝ} (h : HasGappedUniqueGround H Δ) (h0 : 0 < Δ') (hle : Δ' ≤ Δ) :
    HasGappedUniqueGround H Δ' :=
  ⟨h0, h.2.1, fun μ hμ hne => by linarith [h.2.2 μ hμ hne]⟩

/-- Only a Hermitian operator has a gapped unique ground state. -/
theorem gapped_isSelfAdjoint {ι : Type*} [Fintype ι]
    {H : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι} {Δ : ℝ}
    (h : HasGappedUniqueGround H Δ) : IsSelfAdjoint H := by
  by_contra hn
  have := h.2.1
  rw [groundSpace, if_neg hn, finrank_bot] at this
  exact zero_ne_one this

/-- With `E₁` the first excited level, the distance `E₁ - E₀` of the source is the largest
gap: the gaps are exactly the positive numbers up to it. -/
theorem gapped_iff_le_firstExcited {ι : Type*} [Fintype ι]
    {H : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι} {E₁ Δ : ℝ}
    (h1 : Module.finrank ℂ (groundSpace H) = 1)
    (hE : IsLeast {μ : ℝ | Module.End.HasEigenvalue
      (H : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) (μ : ℂ) ∧ μ ≠ groundEnergy H} E₁) :
    HasGappedUniqueGround H Δ ↔ 0 < Δ ∧ Δ ≤ E₁ - groundEnergy H :=
  ⟨fun h => ⟨h.1, by linarith [h.2.2 E₁ hE.1.1 hE.1.2]⟩,
    fun h => ⟨h.1, h1, fun μ hμ hne => by linarith [hE.2 ⟨hμ, hne⟩, h.2]⟩⟩

/-- It is the general notion of a gapped quantum system with a simple lowest level. -/
theorem gapped_iff_isGappedWith {ι : Type*} [Fintype ι]
    {H : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι} {Δ : ℝ} :
    HasGappedUniqueGround H Δ ↔ ∃ E : ℝ, H.IsGappedWith E Δ ∧
      Module.finrank ℂ (Module.End.eigenspace
        (H : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) (E : ℂ)) = 1 := by
  constructor
  · intro h
    have hsa := gapped_isSelfAdjoint h
    have h1 := h.2.1
    rw [groundSpace, if_pos hsa] at h1
    refine ⟨groundEnergy H, ⟨hsa, h.1, ?_, inferInstance, fun z hz => ?_⟩, h1⟩
    · rw [Module.End.hasEigenvalue_iff]
      intro hb
      rw [hb, finrank_bot] at h1
      exact zero_ne_one h1
    · have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hsa
      have hz' : Module.End.HasEigenvalue (H : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) z := by
        rwa [Module.End.hasEigenvalue_iff_mem_spectrum, ← ContinuousLinearMap.spectrum_eq]
      have hre : z = (z.re : ℂ) :=
        (Complex.conj_eq_iff_re.1 (hsym.conj_eigenvalue_eq_self hz')).symm
      have hev : Module.End.HasEigenvalue
          (H : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) (z.re : ℂ) := by
        rw [Module.End.hasEigenvalue_iff_mem_spectrum, ← hre]
        rwa [← ContinuousLinearMap.spectrum_eq]
      by_cases he : z.re = groundEnergy H
      · left; rw [hre, he]
      · exact Or.inr (h.2.2 z.re hev he)
  · rintro ⟨E, ⟨hsa, hΔ, hE, -, hsp⟩, h1⟩
    have hlow : ∀ μ : ℝ, Module.End.HasEigenvalue
        (H : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) (μ : ℂ) → μ = E ∨ E + Δ ≤ μ := by
      intro μ hμ
      have hz : (μ : ℂ) ∈ spectrum ℂ H := by
        rw [ContinuousLinearMap.spectrum_eq]
        exact hμ.mem_spectrum
      rcases hsp _ hz with h | h
      · left; exact_mod_cast h
      · right; simpa using h
    have hg : groundEnergy H = E := IsLeast.csInf_eq ⟨hE, fun μ hμ => by
      rcases hlow μ hμ with h | h <;> linarith⟩
    refine ⟨hΔ, ?_, fun μ hμ hne => ?_⟩
    · rwa [groundSpace, if_pos hsa, hg]
    · rw [hg] at hne ⊢
      exact (hlow μ hμ).resolve_left hne

/-! ### A model with a chemical potential -/

/-- Each site costs its charge. -/
noncomputable def potentialTerm (X : Finset (Fin 2 → ZMod L)) :
    EuclideanSpace ℂ (Finset (Mode L m)) →L[ℂ] EuclideanSpace ℂ (Finset (Mode L m)) :=
  if X.card = 1 then charge (siteModes X) else 0

/-- A diagonal operator has norm at most the largest modulus of its entries. -/
theorem norm_charge_le (Y : Finset (Mode L m)) : ‖charge Y‖ ≤ (Y.card : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hd : ∀ T, charge Y v T = ((T ∩ Y).card : ℂ) * v T := by
    intro T
    conv_lhs => rw [← (EuclideanSpace.basisFun (Finset (Mode L m)) ℂ).sum_repr v]
    simp [map_sum, charge_single, Pi.single_apply, mul_comm]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun T _ => ?_
  rw [hd, norm_mul, mul_pow, Complex.norm_natCast]
  gcongr
  exact Finset.inter_subset_right

/-- The terms of the potential are charge-conserving and even, of strength `m`. -/
theorem potentialTerm_valid [NeZero L] (X : Finset (Fin 2 → ZMod L)) :
    IsChargeConservingTerm (m := m) X (potentialTerm X) ∧
      ‖potentialTerm (m := m) X‖ ≤ m ∧ IsEven (potentialTerm (m := m) X) := by
  unfold potentialTerm
  split_ifs with h
  · refine ⟨⟨Fermion.isSelfAdjoint_charge _, charge_mem _, Commute.refl _⟩, ?_, isEven_charge _⟩
    refine (norm_charge_le _).trans (le_of_eq ?_)
    rw [card_siteModes, h]; simp
  · refine ⟨⟨ContinuousLinearMap.isSelfAdjoint_iff'.2 (map_zero _), zero_mem _,
      Commute.zero_right _⟩, ?_, Commute.zero_right _⟩
    rw [norm_zero]; positivity

/-- Its sum is the total charge. -/
theorem sum_potentialTerm [NeZero L] :
    ∑ X, potentialTerm (m := m) X = charge (Finset.univ : Finset (Mode L m)) := by
  simp only [potentialTerm]
  rw [← Finset.sum_filter]
  refine ext_basis fun S => ?_
  rw [sum_apply, charge_single, Finset.inter_univ]
  simp only [charge_single, ← Finset.sum_smul]
  congr 1
  have hsub : (Finset.univ.filter fun X : Finset (Fin 2 → ZMod L) => X.card = 1) =
      Finset.univ.image fun x => ({x} : Finset (Fin 2 → ZMod L)) := by
    ext X
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.card_eq_one]
    exact exists_congr fun a => eq_comm
  rw [hsub, Finset.sum_image (fun a _ b _ hab => Finset.singleton_inj.1 hab), ← Nat.cast_sum,
    sum_card_inter Finset.univ S, show (siteModes Finset.univ : Finset (Mode L m)) = Finset.univ by
      ext p; simp [siteModes], Finset.inter_univ]

/-- The total charge has the vacuum as simple lowest level, with gap one. -/
theorem charge_univ_gapped {M : Type*} [Fintype M] [LinearOrder M] :
    HasGappedUniqueGround (charge (Finset.univ : Finset M)) 1 := by
  set v : EuclideanSpace ℂ (Finset M) := EuclideanSpace.single ∅ 1
  have hd : ∀ (w : EuclideanSpace ℂ (Finset M)) T,
      charge (Finset.univ : Finset M) w T = (T.card : ℂ) * w T := by
    intro w T
    conv_lhs => rw [← (EuclideanSpace.basisFun (Finset M) ℂ).sum_repr w]
    simp [map_sum, charge_single, Pi.single_apply, mul_comm]
  have hev : ∀ μ : ℝ, Module.End.HasEigenvalue
      (charge (Finset.univ : Finset M) : EuclideanSpace ℂ (Finset M) →ₗ[ℂ]
        EuclideanSpace ℂ (Finset M)) (μ : ℂ) → ∃ n : ℕ, μ = n := by
    intro μ hμ
    obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
    by_contra hn
    refine hw.2 (PiLp.ext fun T => ?_)
    have := congrArg (fun u : EuclideanSpace ℂ (Finset M) => u T) hw.apply_eq_smul
    simp [hd] at this
    rcases this with h | h
    · exact absurd ⟨T.card, (by exact_mod_cast h.symm : μ = T.card)⟩ hn
    · simpa using h
  have hE : groundEnergy (charge (Finset.univ : Finset M)) = 0 := by
    refine IsLeast.csInf_eq ⟨?_, fun μ hμ => ?_⟩
    · exact Module.End.hasEigenvalue_of_hasEigenvector (x := v)
        ⟨Module.End.mem_eigenspace_iff.2 (by simp [v, charge_single]), by simp [v]⟩
    · obtain ⟨n, rfl⟩ := hev μ hμ; positivity
  refine ⟨one_pos, ?_, fun μ hμ hne => ?_⟩
  · have : groundSpace (charge (Finset.univ : Finset M)) = ℂ ∙ v := by
      rw [groundSpace, if_pos (Fermion.isSelfAdjoint_charge _), hE]
      ext w
      rw [Module.End.mem_eigenspace_iff, Submodule.mem_span_singleton]
      constructor
      · intro h
        refine ⟨w ∅, PiLp.ext fun T => ?_⟩
        by_cases hT : T = ∅
        · simp [hT, v]
        · have := congrArg (fun u : EuclideanSpace ℂ (Finset M) => u T) h
          simp [hd, hT] at this
          simp [v, hT, this]
      · rintro ⟨c, rfl⟩
        simp [v, charge_single]
    rw [this, finrank_span_singleton (by simp [v])]
  · obtain ⟨n, rfl⟩ := hev μ hμ
    rw [hE] at hne ⊢
    have : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (by exact_mod_cast hne)
    rw [zero_add]; exact_mod_cast this

/-- The fluxes do not move a chemical potential, which thus has no Hall conductance, while every
hypothesis of the quantisation theorem holds for it. -/
theorem potential_example [NeZero L] (R : ℕ) :
    HasGappedUniqueGround (∑ X, potentialTerm (L := L) (m := m) X) 1 ∧
      (∀ X, potentialTerm (L := L) (m := m) X ≠ 0 →
        ∀ x ∈ X, ∀ y ∈ X, torusDist x y ≤ R) ∧
      hallConductance (spreadTwistedHamiltonian (potentialTerm (L := L) (m := m))) = 0 := by
  refine ⟨sum_potentialTerm (L := L) (m := m) ▸ charge_univ_gapped, fun X hX x hx y hy => ?_, ?_⟩
  · have h1 : X.card = 1 := by by_contra h; exact hX (by simp [potentialTerm, h])
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h1
    simp only [Finset.mem_singleton] at hx hy
    simp [hx, hy, torusDist]
  · have : spreadTwistedHamiltonian (potentialTerm (L := L) (m := m)) =
        fun _ => ∑ X, potentialTerm (m := m) X := by
      funext θ
      refine Finset.sum_congr rfl fun X _ => ?_
      split_ifs with hd
      swap; · rfl
      refine ext_basis fun S => PiLp.ext fun T => ?_
      rw [sitePhase_conj_apply]
      by_cases hT : T = S
      · subst hT; simp
      · have : potentialTerm (m := m) X (EuclideanSpace.single S 1) T = 0 := by
          unfold potentialTerm
          split_ifs <;> simp [charge_single, hT]
        simp [this]
    rw [this, hallConductance_const]

/-! ### Terms -/

/-- A hop between two modes with its reverse, together with their interaction, is a term at their
sites. -/
theorem hop_term [NeZero L] (p q : Mode L m) (hpq : p ≠ q) (U : ℝ) :
    IsChargeConservingTerm ({siteOf p, siteOf q} : Finset (Fin 2 → ZMod L))
      (star (annihilation q) * annihilation p + star (annihilation p) * annihilation q +
        (U : ℂ) • (charge {p} * charge {q})) := by
  set X : Finset (Fin 2 → ZMod L) := {siteOf p, siteOf q} with hX
  have hp : p ∈ (siteModes X : Finset (Mode L m)) := by simp [siteModes, hX]
  have hq : q ∈ (siteModes X : Finset (Mode L m)) := by simp [siteModes, hX]
  have hmem : ∀ r ∈ (siteModes X : Finset (Mode L m)),
      annihilation r ∈ operatorsOn (siteModes X : Finset (Mode L m)) := fun r hr =>
    StarAlgebra.subset_adjoin ℂ _ ⟨r, hr, rfl⟩
  have hcomm : Commute (charge ({p} : Finset (Mode L m))) (charge {q}) := by
    refine ext_basis fun S => ?_
    simp [mul_apply_eq_comp, charge_single, smul_smul, mul_comm]
  have hhop : ∀ a b : Mode L m, a ≠ b → a ∈ (siteModes X : Finset (Mode L m)) →
      b ∈ (siteModes X : Finset (Mode L m)) →
      Commute (charge (siteModes X : Finset (Mode L m))) (star (annihilation b) * annihilation a) := by
    intro a b hab ha hb
    refine ext_basis fun S => ?_
    by_cases h1 : a ∈ S
    · by_cases h2 : b ∈ S
      · have hb' : b ∈ S.erase a := Finset.mem_erase.2 ⟨hab.symm, h2⟩
        simp [mul_apply_eq_comp, annihilation_single, star_annihilation_single, charge_single, h1, hb']
      · have hb' : b ∉ S.erase a := fun h => h2 (Finset.mem_of_mem_erase h)
        have hcard : (insert b (S.erase a) ∩ siteModes X).card = (S ∩ siteModes X).card := by
          rw [Finset.insert_inter_of_mem hb, Finset.card_insert_of_notMem (by simp [h2]),
            Finset.erase_inter, Finset.card_erase_add_one (Finset.mem_inter.2 ⟨h1, ha⟩)]
        simp [mul_apply_eq_comp, annihilation_single, star_annihilation_single, charge_single, h1,
          hb', hcard, smul_smul, mul_comm]
    · simp [mul_apply_eq_comp, annihilation_single, charge_single, h1]
  refine ⟨?_, ?_, ?_⟩
  · have hadd : ∀ A B : EuclideanSpace ℂ (Finset (Mode L m)) →L[ℂ]
        EuclideanSpace ℂ (Finset (Mode L m)), star (A + B) = star A + star B := fun A B => by
      simp only [ContinuousLinearMap.star_eq_adjoint, map_add]
    have hsmul : ∀ A : EuclideanSpace ℂ (Finset (Mode L m)) →L[ℂ]
        EuclideanSpace ℂ (Finset (Mode L m)), star ((U : ℂ) • A) = (U : ℂ) • star A := fun A => by
      simp only [ContinuousLinearMap.star_eq_adjoint, map_smulₛₗ, Complex.conj_ofReal]
    rw [isSelfAdjoint_iff, hadd, hadd, hsmul, star_mul, star_mul, star_mul, star_star, star_star,
      (Fermion.isSelfAdjoint_charge _).star_eq, (Fermion.isSelfAdjoint_charge _).star_eq, hcomm.eq,
      add_comm (star (annihilation p) * annihilation q)]
  · refine add_mem (add_mem (mul_mem (star_mem (hmem q hq)) (hmem p hp))
      (mul_mem (star_mem (hmem p hp)) (hmem q hq))) (SMulMemClass.smul_mem _ (mul_mem ?_ ?_))
    · exact operatorsOn_mono (Finset.singleton_subset_iff.2 hp) (charge_mem _)
    · exact operatorsOn_mono (Finset.singleton_subset_iff.2 hq) (charge_mem _)
  · refine ((hhop p q hpq hp hq).add_right (hhop q p hpq.symm hq hp)).add_right
      (ext_basis fun S => ?_)
    simp [mul_apply_eq_comp, charge_single, smul_smul, mul_comm]

/-- Strength aside: support, self-adjointness and conservation of charge are needed. -/
theorem not_chargeConservingTerm :
    ¬ IsChargeConservingTerm (m := 1) ({0} : Finset (Fin 2 → ZMod 3))
        (star (annihilation (mk (1 : Fin 3) 0 (0 : Fin 1))) * annihilation (mk 0 1 0) +
          star (annihilation (mk (0 : Fin 3) 1 (0 : Fin 1))) * annihilation (mk 1 0 0)) ∧
      ¬ IsChargeConservingTerm (m := 1) ({0} : Finset (Fin 2 → ZMod 3))
        (annihilation (mk 0 0 0) + star (annihilation (mk 0 0 0))) ∧
      ¬ IsChargeConservingTerm (m := 1) ({0} : Finset (Fin 2 → ZMod 3))
        (Complex.I • charge (siteModes {(0 : Fin 2 → ZMod 3)})) := by
  have hne : siteOf (mk (0 : Fin 3) 0 (0 : Fin 1)) = 0 := by
    rw [siteOf_mk]; funext k; fin_cases k <;> simp
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hq : mk (1 : Fin 3) 0 (0 : Fin 1) ∉ siteModes ({0} : Finset (Fin 2 → ZMod 3)) := by
      rw [mk_mem_siteModes, Finset.mem_singleton]
      intro h
      have := congrFun h 0
      simp at this
    have := congrArg (fun B : EuclideanSpace ℂ (Finset (Mode 3 1)) →L[ℂ]
      EuclideanSpace ℂ (Finset (Mode 3 1)) =>
        B (EuclideanSpace.single {mk (0 : Fin 3) 1 (0 : Fin 1)} 1) {mk (1 : Fin 3) 0 (0 : Fin 1)})
      (commute_numberOp hq h.2.1).eq
    simp [mul_apply_eq_comp, annihilation_single, star_annihilation_single,
      Finset.filter_singleton] at this
  · have := coeff_eq_zero h (S := ∅) (T := {mk 0 0 0})
      (by simp [siteModes, hne])
    simp [annihilation_single, star_annihilation_single] at this
  · have := congrArg (fun B : EuclideanSpace ℂ (Finset (Mode 3 1)) →L[ℂ]
      EuclideanSpace ℂ (Finset (Mode 3 1)) => B (EuclideanSpace.single {mk 0 0 0} 1) {mk 0 0 0})
      h.1.star_eq
    simp [star_smul, (Fermion.isSelfAdjoint_charge _).star_eq, charge_single, siteModes, hne] at this
    have := congrArg Complex.im this
    norm_num at this

/-- A hop conserves the total charge, so it is no term when it leaves the set. -/
theorem not_term_one_site :
    ¬ IsChargeConservingTerm (m := 1) ({![0, 0]} : Finset (Fin 2 → ZMod 3))
      (star (annihilation (mk (1 : Fin 3) 0 (0 : Fin 1))) * annihilation (mk 0 0 0) +
        star (annihilation (mk (0 : Fin 3) 0 (0 : Fin 1))) * annihilation (mk 1 0 0)) := by
  intro h
  have hs : (siteModes {![(0 : ZMod 3), 0]} : Finset (Mode 3 1)) = {mk 0 0 0} := by decide
  have := coeff_eq_zero h (S := {mk 0 0 0}) (T := {mk 1 0 0}) (by simp [hs])
  simp [mul_apply_eq_comp, annihilation_single, star_annihilation_single,
    Finset.filter_singleton] at this

/-- A term commutes with the charge of its own sites exactly when it commutes with the total
charge, as the source asks. -/
theorem commute_charge_iff_total {X : Finset (Fin 2 → ZMod L)}
    {A : EuclideanSpace ℂ (Finset (Mode L m)) →L[ℂ] EuclideanSpace ℂ (Finset (Mode L m))}
    (hA : A ∈ operatorsOn (siteModes X)) :
    Commute (charge (siteModes X)) A ↔ Commute (charge (Finset.univ : Finset (Mode L m))) A := by
  have hc : Commute (charge ((siteModes X : Finset (Mode L m))ᶜ)) A :=
    Commute.sum_left _ _ _ fun j hj => commute_numberOp (Finset.mem_compl.1 hj) hA
  rw [← Finset.union_compl (siteModes X : Finset (Mode L m)), charge_union _ _ disjoint_compl_right]
  refine ⟨fun h => h.add_left hc, fun h => ?_⟩
  have := h.sub_left hc
  rwa [add_sub_cancel_right] at this

/-- The source's assumptions on a term — in the algebra of its sites, self-adjoint, commuting
with the total charge — are the conditions of the definition. -/
theorem isChargeConservingTerm_iff_source {X : Finset (Fin 2 → ZMod L)}
    {A : EuclideanSpace ℂ (Finset (Mode L m)) →L[ℂ] EuclideanSpace ℂ (Finset (Mode L m))} :
    IsChargeConservingTerm X A ↔ IsSelfAdjoint A ∧ A ∈ operatorsOn (siteModes X) ∧
      Commute (charge (Finset.univ : Finset (Mode L m))) A :=
  and_congr_right fun _ => and_congr_right fun hA => commute_charge_iff_total hA

/-- A term is even. -/
theorem isEven_of_term {X : Finset (Fin 2 → ZMod L)}
    {A : EuclideanSpace ℂ (Finset (Mode L m)) →L[ℂ] EuclideanSpace ℂ (Finset (Mode L m))}
    (hA : IsChargeConservingTerm X A) : IsEven A := by
  rw [isEven_iff]
  intro S T hne
  have h := congrArg (fun B : EuclideanSpace ℂ (Finset (Mode L m)) →L[ℂ]
    EuclideanSpace ℂ (Finset (Mode L m)) => B (EuclideanSpace.single S 1) T)
      ((commute_charge_iff_total hA.2.1).1 hA.2.2).eq
  have hd : ∀ (v : EuclideanSpace ℂ (Finset (Mode L m))),
      charge Finset.univ v T = (T.card : ℂ) * v T := by
    intro v
    conv_lhs => rw [← (EuclideanSpace.basisFun (Finset (Mode L m)) ℂ).sum_repr v]
    simp [map_sum, charge_single, Pi.single_apply, mul_comm]
  simp only [mul_apply_eq_comp, hd, charge_single, Finset.inter_univ, map_smul, PiLp.smul_apply,
    smul_eq_mul] at h
  rw [Nat.cast_injective (mul_right_cancel₀ hne h)]

/-- Two neighbouring sites on the torus of size three. -/
abbrev pairLift : (Fin 2 → ZMod 3) → Fin 2 → ℤ :=
  fun x => ![((x 0).val : ℤ), (x 1).val]

/-- A hop by one site along the first axis with its reverse, as a term of a Hamiltonian. -/
noncomputable def hopFamily : Finset (Fin 2 → ZMod 3) →
    EuclideanSpace ℂ (Finset (Mode 3 1)) →L[ℂ] EuclideanSpace ℂ (Finset (Mode 3 1)) :=
  Pi.single {![0, 0], ![1, 0]} (star (annihilation (mk 1 0 0)) * annihilation (mk 0 0 0) +
    star (annihilation (mk 0 0 0)) * annihilation (mk 1 0 0))

/-- The coefficients of the hop and of its reverse with spread fluxes: they are conjugate, as the
twist is unitary. -/
theorem spread_hopFamily (θ : Fin 2 → ℝ) :
    spreadTwistedHamiltonian hopFamily θ (EuclideanSpace.single {mk 0 0 0} 1) {mk 1 0 0} =
      Complex.exp (Complex.I * ((θ 0 / 3 : ℝ) : ℂ)) ∧
    spreadTwistedHamiltonian hopFamily θ (EuclideanSpace.single {mk 1 0 0} 1) {mk 0 0 0} =
      Complex.exp (-(Complex.I * ((θ 0 / 3 : ℝ) : ℂ))) := by
  have h0 : (siteModes {![(0 : ZMod 3), 0]} : Finset (Mode 3 1)) = {mk 0 0 0} := by decide
  have h1 : (siteModes {![(1 : ZMod 3), 0]} : Finset (Mode 3 1)) = {mk 1 0 0} := by decide
  have hne : (![(0 : ZMod 3), 0]) ∉ ({![1, 0]} : Finset (Fin 2 → ZMod 3)) := by decide
  have hA : IsChargeConservingTerm (m := 1) ({![(0 : ZMod 3), 0], ![1, 0]} : Finset _)
      (hopFamily {![(0 : ZMod 3), 0], ![1, 0]}) := by
    have h := hop_term (m := 1) (mk (0 : Fin 3) 0 0) (mk 1 0 0) (by decide) 0
    rw [show ({siteOf (mk (0 : Fin 3) 0 (0 : Fin 1)), siteOf (mk (1 : Fin 3) 0 (0 : Fin 1))} :
      Finset (Fin 2 → ZMod 3)) = {![0, 0], ![1, 0]} by decide] at h
    rw [hopFamily, Pi.single_eq_same]
    refine (congrArg _ (ext_basis fun S => ?_)).mp h
    simp
  have hs : IsShortLift ({![(0 : ZMod 3), 0], ![1, 0]} : Finset _) pairLift := by
    refine ⟨fun x _ => funext fun k => by fin_cases k <;> simp [pairLift], fun x hx y hy k => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> fin_cases k <;>
      simp [pairLift, -ZMod.natCast_val, show (1 : ZMod 3).val = 1 from rfl]
  rw [spreadTwistedHamiltonian, Finset.sum_eq_single {![(0 : ZMod 3), 0], ![1, 0]}
    (fun X _ hX => by split_ifs <;> simp [hopFamily, Pi.single_eq_of_ne hX])
    (fun hu => absurd (Finset.mem_univ _) hu), dif_pos ⟨⟨_, hs⟩, hA⟩,
    twistTerm_eq ⟨⟨_, hs⟩, hA⟩ hs]
  constructor <;> rw [sitePhase_conj_apply] <;>
    simp [hopFamily, phase, pairLift, -ZMod.natCast_val,
    Finset.sum_insert hne, h0, h1, Fin.sum_univ_two, mul_apply_eq_comp, annihilation_single,
    star_annihilation_single, Finset.filter_singleton, show (1 : ZMod 3).val = 1 from rfl]

/-- The shortest unrolling of the sites across the seam of the torus of size three. -/
abbrev seamLift : (Fin 2 → ZMod 3) → Fin 2 → ℤ :=
  fun x => ![(x 0).valMinAbs, (x 1).valMinAbs]

/-- A hop from the last column to the first with its reverse, as a term of a Hamiltonian. -/
noncomputable def seamFamily : Finset (Fin 2 → ZMod 3) →
    EuclideanSpace ℂ (Finset (Mode 3 1)) →L[ℂ] EuclideanSpace ℂ (Finset (Mode 3 1)) :=
  Pi.single {![2, 0], ![0, 0]} (star (annihilation (mk 0 0 0)) * annihilation (mk 2 0 0) +
    star (annihilation (mk 2 0 0)) * annihilation (mk 0 0 0))

/-- A hop across the seam gains the share `θ₀ / L` like every other, although the sites' own
coordinates are no short lift. -/
theorem spread_seam (θ : Fin 2 → ℝ) :
    spreadTwistedHamiltonian seamFamily θ (EuclideanSpace.single {mk 2 0 0} 1) {mk 0 0 0} =
      Complex.exp (Complex.I * ((θ 0 / 3 : ℝ) : ℂ)) := by
  have h0 : (siteModes {![(0 : ZMod 3), 0]} : Finset (Mode 3 1)) = {mk 0 0 0} := by decide
  have h2 : (siteModes {![(2 : ZMod 3), 0]} : Finset (Mode 3 1)) = {mk 2 0 0} := by decide
  have hne : (![(2 : ZMod 3), 0]) ∉ ({![0, 0]} : Finset (Fin 2 → ZMod 3)) := by decide
  have hA : IsChargeConservingTerm (m := 1) ({![(2 : ZMod 3), 0], ![0, 0]} : Finset _)
      (seamFamily {![(2 : ZMod 3), 0], ![0, 0]}) := by
    have h := hop_term (m := 1) (mk (2 : Fin 3) 0 0) (mk 0 0 0) (by decide) 0
    rw [show ({siteOf (mk (2 : Fin 3) 0 (0 : Fin 1)), siteOf (mk (0 : Fin 3) 0 (0 : Fin 1))} :
      Finset (Fin 2 → ZMod 3)) = {![2, 0], ![0, 0]} by decide] at h
    rw [seamFamily, Pi.single_eq_same]
    refine (congrArg _ (ext_basis fun S => ?_)).mp h
    simp
  have v2 : (2 : ZMod 3).valMinAbs = -1 := by decide
  have hs : IsShortLift ({![(2 : ZMod 3), 0], ![0, 0]} : Finset _) seamLift := by
    refine ⟨fun x _ => funext fun k => by fin_cases k <;> simp [seamLift], fun x hx y hy k => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> fin_cases k <;> simp [seamLift, v2]
  rw [spreadTwistedHamiltonian, Finset.sum_eq_single {![(2 : ZMod 3), 0], ![0, 0]}
    (fun X _ hX => by split_ifs <;> simp [seamFamily, Pi.single_eq_of_ne hX])
    (fun hu => absurd (Finset.mem_univ _) hu), dif_pos ⟨⟨_, hs⟩, hA⟩,
    twistTerm_eq ⟨⟨_, hs⟩, hA⟩ hs, sitePhase_conj_apply]
  simp [seamFamily, phase, seamLift, v2, -ZMod.natCast_val, neg_div,
    Finset.sum_insert hne, h0, h2, Fin.sum_univ_two, mul_apply_eq_comp, annihilation_single,
    star_annihilation_single, Finset.filter_singleton]

/-- A hop by one site along the second axis with its reverse, as a term of a Hamiltonian. -/
noncomputable def upFamily : Finset (Fin 2 → ZMod 3) →
    EuclideanSpace ℂ (Finset (Mode 3 1)) →L[ℂ] EuclideanSpace ℂ (Finset (Mode 3 1)) :=
  Pi.single {![0, 0], ![0, 1]} (star (annihilation (mk 0 1 0)) * annihilation (mk 0 0 0) +
    star (annihilation (mk 0 0 0)) * annihilation (mk 0 1 0))

/-- A hop along the second axis gains the share of the second flux and none of the first. -/
theorem spread_hop_second (θ : Fin 2 → ℝ) :
    spreadTwistedHamiltonian upFamily θ (EuclideanSpace.single {mk 0 0 0} 1) {mk 0 1 0} =
      Complex.exp (Complex.I * ((θ 1 / 3 : ℝ) : ℂ)) := by
  have h0 : (siteModes {![(0 : ZMod 3), 0]} : Finset (Mode 3 1)) = {mk 0 0 0} := by decide
  have h1 : (siteModes {![(0 : ZMod 3), 1]} : Finset (Mode 3 1)) = {mk 0 1 0} := by decide
  have hne : (![(0 : ZMod 3), 0]) ∉ ({![0, 1]} : Finset (Fin 2 → ZMod 3)) := by decide
  have hA : IsChargeConservingTerm (m := 1) ({![(0 : ZMod 3), 0], ![0, 1]} : Finset _)
      (upFamily {![(0 : ZMod 3), 0], ![0, 1]}) := by
    have h := hop_term (m := 1) (mk (0 : Fin 3) 0 0) (mk 0 1 0) (by decide) 0
    rw [show ({siteOf (mk (0 : Fin 3) 0 (0 : Fin 1)), siteOf (mk (0 : Fin 3) 1 (0 : Fin 1))} :
      Finset (Fin 2 → ZMod 3)) = {![0, 0], ![0, 1]} by decide] at h
    rw [upFamily, Pi.single_eq_same]
    refine (congrArg _ (ext_basis fun S => ?_)).mp h
    simp
  have hs : IsShortLift ({![(0 : ZMod 3), 0], ![0, 1]} : Finset _) pairLift := by
    refine ⟨fun x _ => funext fun k => by fin_cases k <;> simp [pairLift], fun x hx y hy k => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> fin_cases k <;>
      simp [pairLift, -ZMod.natCast_val, show (1 : ZMod 3).val = 1 from rfl]
  rw [spreadTwistedHamiltonian, Finset.sum_eq_single {![(0 : ZMod 3), 0], ![0, 1]}
    (fun X _ hX => by split_ifs <;> simp [upFamily, Pi.single_eq_of_ne hX])
    (fun hu => absurd (Finset.mem_univ _) hu), dif_pos ⟨⟨_, hs⟩, hA⟩,
    twistTerm_eq ⟨⟨_, hs⟩, hA⟩ hs, sitePhase_conj_apply]
  simp [upFamily, phase, pairLift, -ZMod.natCast_val,
    Finset.sum_insert hne, h0, h1, Fin.sum_univ_two, mul_apply_eq_comp, annihilation_single,
    star_annihilation_single, Finset.filter_singleton, show (1 : ZMod 3).val = 1 from rfl]

/-- A hop by one site along the first axis, twisted as a term of a Hamiltonian, gains the phase
`θ₀ / L`: the gauge transformation stands on the left of the term and its adjoint on the right. -/
theorem spread_hop (θ : Fin 2 → ℝ) :
    spreadTwistedHamiltonian hopFamily θ
        (EuclideanSpace.single {mk 0 0 0} 1) {mk 1 0 0} =
      Complex.exp (Complex.I * ((θ 0 / 3 : ℝ) : ℂ)) :=
  (spread_hopFamily θ).1

/-- The hop back loses that phase. -/
theorem spread_hop_back (θ : Fin 2 → ℝ) :
    spreadTwistedHamiltonian hopFamily θ
        (EuclideanSpace.single {mk 1 0 0} 1) {mk 0 0 0} =
      Complex.exp (-(Complex.I * ((θ 0 / 3 : ℝ) : ℂ))) :=
  (spread_hopFamily θ).2

/-- On one occupied mode the phase is that of its site. -/
theorem phase_univ_singleton [NeZero L] (a : (Fin 2 → ZMod L) → ℝ) (p : Mode L m) :
    phase a Finset.univ {p} = a (siteOf p) := by
  rw [phase, Finset.sum_eq_single (siteOf p) (fun x _ hx => ?_)
    fun h => absurd (Finset.mem_univ _) h]
  · simp [siteModes]
  · simp [siteModes, Ne.symm hx]

/-- The phase of a set of modes adds the phases of their sites. -/
theorem phase_univ_eq [NeZero L] (a : (Fin 2 → ZMod L) → ℝ) (U : Finset (Mode L m)) :
    phase a Finset.univ U = ∑ p ∈ U, a (siteOf p) := by
  rw [phase, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := siteOf)
    (fun p _ => Finset.mem_univ _) fun p => a (siteOf p)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.1 hp).2] :
      ∀ p ∈ U.filter (fun p => siteOf p = x), a (siteOf p) = a x),
    Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 2
  congr 1
  ext p
  simp [siteModes]

/-- A hop with its reverse as a term at the sites of its two modes. -/
noncomputable def hopAt [NeZero L] (p q : Mode L m) : Finset (Fin 2 → ZMod L) →
    EuclideanSpace ℂ (Finset (Mode L m)) →L[ℂ] EuclideanSpace ℂ (Finset (Mode L m)) :=
  Pi.single {siteOf p, siteOf q} (star (annihilation q) * annihilation p +
    star (annihilation p) * annihilation q)

/-- A hop gains the angle of its term at the half torus it enters and loses that of the half
torus it leaves. -/
theorem twistedHamiltonian_hopAt [NeZero L] (R : ℝ) {p q : Mode L m} (hpq : p ≠ q)
    (θx φx θy φy : ℝ) :
    twistedHamiltonian R (hopAt p q) θx φx θy φy (EuclideanSpace.single {p} 1) {q} =
      Complex.exp (Complex.I *
        (((if coordinate (siteOf q) 0 ≤ L / 2 then
              twistAngle R {siteOf p, siteOf q} 0 θx φx else 0) +
            (if coordinate (siteOf q) 1 ≤ L / 2 then
              twistAngle R {siteOf p, siteOf q} 1 θy φy else 0) -
          ((if coordinate (siteOf p) 0 ≤ L / 2 then
              twistAngle R {siteOf p, siteOf q} 0 θx φx else 0) +
            (if coordinate (siteOf p) 1 ≤ L / 2 then
              twistAngle R {siteOf p, siteOf q} 1 θy φy else 0)) : ℝ) : ℂ)) := by
  rw [twistedHamiltonian, Finset.sum_eq_single {siteOf p, siteOf q}
    (fun X _ hX => by simp [hopAt, halfTwist, Pi.single_eq_of_ne hX])
    (fun hu => absurd (Finset.mem_univ _) hu), halfTwist_halfTwist, phase_conj_apply,
    phase_univ_singleton, phase_univ_singleton]
  simp [hopAt, mul_apply_eq_comp, annihilation_single, star_annihilation_single,
    Finset.filter_singleton, Ne.symm hpq]

/-- On the torus of size four with range one the lines are `1` and `3` and the half tori hold the
coordinates `1` and `2`: a hop across the line `1` gains `θ`, one across the line `3` gains `φ`,
one between the lines nothing, and in the second direction the fluxes of that direction count. -/
theorem twistedHamiltonian_lines (θx φx θy φy : ℝ) :
    twistedHamiltonian 1 (hopAt (mk 0 0 0) (mk 1 0 0)) θx φx θy φy
        (EuclideanSpace.single {(mk 0 0 0 : Mode 4 1)} 1) {mk 1 0 0} =
      Complex.exp (Complex.I * θx) ∧
    twistedHamiltonian 1 (hopAt (mk 2 0 0) (mk 3 0 0)) θx φx θy φy
        (EuclideanSpace.single {(mk 2 0 0 : Mode 4 1)} 1) {mk 3 0 0} =
      Complex.exp (Complex.I * φx) ∧
    twistedHamiltonian 1 (hopAt (mk 1 0 0) (mk 2 0 0)) θx φx θy φy
        (EuclideanSpace.single {(mk 1 0 0 : Mode 4 1)} 1) {mk 2 0 0} = 1 ∧
    twistedHamiltonian 1 (hopAt (mk 0 0 0) (mk 0 1 0)) θx φx θy φy
        (EuclideanSpace.single {(mk 0 0 0 : Mode 4 1)} 1) {mk 0 1 0} =
      Complex.exp (Complex.I * θy) ∧
    twistedHamiltonian 1 (hopAt (mk 0 2 0) (mk 0 3 0)) θx φx θy φy
        (EuclideanSpace.single {(mk 0 2 0 : Mode 4 1)} 1) {mk 0 3 0} =
      Complex.exp (Complex.I * φy) := by
  have e : ∀ a b : Fin 4, siteOf (mk a b 0 : Mode 4 1) = ![((a : ℕ) : ZMod 4), ((b : ℕ) : ZMod 4)] :=
    fun a b => rfl
  have t1 : ∀ (X : Finset (Fin 2 → ZMod 4)) (k : Fin 2) (θ φ : ℝ), twistAngle 1 X k θ φ =
      if ∃ s ∈ X, ((coordinate s k : ℤ) - 1).natAbs < 1 then θ
      else if ∃ s ∈ X, (2 * (coordinate s k : ℤ) - 4 - 2).natAbs < 2 then -φ else 0 :=
    fun X k θ φ => by simpa using twistAngle_natCast 1 X k θ φ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [twistedHamiltonian_hopAt 1 (by decide)] <;>
    simp [e, t1, coordinate, -ZMod.natCast_val, show (1 : ZMod 4) ≠ 0 by decide,
      show (2 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 0 by decide,
      show (1 : ZMod 4).val = 1 from rfl,
      show (2 : ZMod 4).val = 2 from rfl, show (3 : ZMod 4).val = 3 from rfl]

/-- With a range below one only sites on the line `3` see the second flux: a hop from the
coordinate `2` onto it gains that flux. -/
theorem twistedHamiltonian_secondLine (φ : ℝ) :
    twistedHamiltonian (L := 4) (m := 1) (1 / 4)
        (fun X => if X = {![(2 : ZMod 4), 0], ![3, 0]} then
          star (annihilation (toLex ((3 : Fin 4), toLex ((0 : Fin 4), (0 : Fin 1))) : Mode 4 1)) *
            annihilation (toLex ((2 : Fin 4), toLex ((0 : Fin 4), (0 : Fin 1))) : Mode 4 1)
          else 0) 0 φ 0 0 =
      Complex.exp (Complex.I * φ) •
          (star (annihilation (toLex ((3 : Fin 4), toLex ((0 : Fin 4), (0 : Fin 1))) : Mode 4 1)) *
            annihilation (toLex ((2 : Fin 4), toLex ((0 : Fin 4), (0 : Fin 1))) : Mode 4 1)) := by
  have e2 : coordinate (![(2 : ZMod 4), 0]) 0 = 2 := by decide
  have e3 : coordinate (![(3 : ZMod 4), 0]) 0 = 3 := by decide
  set p : Mode 4 1 := toLex ((2 : Fin 4), toLex ((0 : Fin 4), (0 : Fin 1))) with hp
  set q : Mode 4 1 := toLex ((3 : Fin 4), toLex ((0 : Fin 4), (0 : Fin 1))) with hq
  have sp : siteOf p = ![2, 0] := by rw [hp]; decide
  have sq : siteOf q = ![3, 0] := by rw [hq]; decide
  have hpq : q ≠ p := by rw [hp, hq]; decide
  have hT : twistAngle (1 / 4) {![(2 : ZMod 4), 0], ![3, 0]} 0 0 φ = -φ := by
    simp [twistAngle, e2, e3]
    norm_num
  have hU : twistAngle (1 / 4) {![(2 : ZMod 4), 0], ![3, 0]} 1 0 0 = 0 := by
    simp [twistAngle]
  rw [twistedHamiltonian, Finset.sum_eq_single {![(2 : ZMod 4), 0], ![3, 0]}
    (fun X _ hX => by simp [halfTwist, hX]) (fun hu => absurd (Finset.mem_univ _) hu), if_pos rfl,
    hT, hU, halfTwist_halfTwist]
  refine ext_basis fun S => PiLp.ext fun T => ?_
  rw [phase_conj_apply, phase_univ_eq, phase_univ_eq]
  by_cases hS : p ∈ S
  swap
  · simp [mul_apply_eq_comp, annihilation_single, hS]
  by_cases hq' : q ∈ S
  · simp [mul_apply_eq_comp, annihilation_single, star_annihilation_single, hS, hq', hpq]
  by_cases hTS : T = insert q (S.erase p)
  · subst hTS
    rw [Finset.sum_insert (fun h => hq' (Finset.mem_of_mem_erase h)),
      ← Finset.add_sum_erase S _ hS]
    simp [mul_apply_eq_comp, annihilation_single, star_annihilation_single, hS, hq', sp, sq,
      e2, e3]
  · simp [mul_apply_eq_comp, annihilation_single, star_annihilation_single, hS, hq', hTS,
      PiLp.single_apply]

/-- The charge of one site takes exactly the values `0, …, m`: it is a site of charge up to
`q_max = m`. -/
theorem hasEigenvalue_charge_site [NeZero L] (x : Fin 2 → ZMod L) (c : ℂ) :
    Module.End.HasEigenvalue (charge (siteModes {x} : Finset (Mode L m)) :
      EuclideanSpace ℂ (Finset (Mode L m)) →ₗ[ℂ]
        EuclideanSpace ℂ (Finset (Mode L m))) c ↔ ∃ k ≤ m, c = k := by
  rw [hasEigenvalue_charge_iff, card_siteModes, Finset.card_singleton, one_mul]

/-- The source bounds the sum of the norms of the terms at each site by `J`: then every term at a
nonempty set has norm at most `J`. -/
theorem norm_le_of_siteBound [NeZero L] {J : ℝ}
    {h : Finset (Fin 2 → ZMod L) →
      EuclideanSpace ℂ (Finset (Mode L m)) →L[ℂ] EuclideanSpace ℂ (Finset (Mode L m))}
    (hJ : ∀ s, ∑ X ∈ Finset.univ.filter (s ∈ ·), ‖h X‖ ≤ J)
    {X : Finset (Fin 2 → ZMod L)} (hX : X.Nonempty) : ‖h X‖ ≤ J := by
  obtain ⟨s, hs⟩ := hX
  exact (Finset.single_le_sum (f := fun X => ‖h X‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_filter.2 ⟨Finset.mem_univ X, hs⟩)).trans (hJ s)

/-- Conversely, with the range `R` fixed the bound on each term bounds the sum at each site: the
two ways of measuring the strength differ by the factor `2 ^ ((2 R + 1) ^ 2)`. -/
theorem siteBound_of_norm_le [NeZero L] {J : ℝ} (hJ : 0 ≤ J) {R : ℕ}
    {h : Finset (Fin 2 → ZMod L) →
      EuclideanSpace ℂ (Finset (Mode L m)) →L[ℂ] EuclideanSpace ℂ (Finset (Mode L m))}
    (hb : ∀ X, ‖h X‖ ≤ J) (hR : ∀ X, h X ≠ 0 → ∀ x ∈ X, ∀ y ∈ X, torusDist x y ≤ R)
    (s : Fin 2 → ZMod L) :
    ∑ X ∈ Finset.univ.filter (s ∈ ·), ‖h X‖ ≤ ((2 : ℝ) ^ ((2 * R + 1) ^ 2)) * J := by
  set D : Finset (Fin 2 → ZMod L) := Finset.univ.filter fun y => torusDist s y ≤ R
  have hD : D.card ≤ (2 * R + 1) ^ 2 := by
    have : D ⊆ (Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-(R : ℤ)) R).image
        fun d k => s k - (d k : ZMod L) := by
      intro y hy
      have hy' := (Finset.mem_filter.1 hy).2
      refine Finset.mem_image.2 ⟨fun k => (s k - y k).valMinAbs,
        Fintype.mem_piFinset.2 fun k => ?_, funext fun k => by simp⟩
      have hk : (s k - y k).valMinAbs.natAbs ≤ R :=
        (Finset.le_sup (f := fun i => (s i - y i).valMinAbs.natAbs) (Finset.mem_univ k)).trans hy'
      rw [Finset.mem_Icc]; omega
    refine (Finset.card_le_card this).trans (Finset.card_image_le.trans_eq ?_)
    simp
    ring_nf
    congr 1
  calc ∑ X ∈ Finset.univ.filter (s ∈ ·), ‖h X‖
      = ∑ X ∈ D.powerset.filter (s ∈ ·), ‖h X‖ := by
        refine (Finset.sum_subset (fun X hX => ?_) fun X hX hX' => ?_).symm
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hX).2⟩
        · by_contra hne
          refine hX' (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun y hy => ?_,
            (Finset.mem_filter.1 hX).2⟩)
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
            hR X (fun h0 => hne (by rw [h0, norm_zero])) s (Finset.mem_filter.1 hX).2 y hy⟩
    _ ≤ ∑ _X ∈ D.powerset.filter (s ∈ ·), J := Finset.sum_le_sum fun X _ => hb X
    _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ hJ
        refine le_trans (Nat.cast_le.2 ((Finset.card_filter_le _ _).trans_eq (Finset.card_powerset D))) ?_
        push_cast
        exact pow_le_pow_right₀ (by norm_num) hD

end Quantum.HallConductanceTest
