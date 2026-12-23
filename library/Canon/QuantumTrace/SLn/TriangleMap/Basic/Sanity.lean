import Canon.QuantumTrace.SLn.TriangleMap.Basic
import Canon.Lemmas.FurtherTheory.CornerGeneration.Triangle
import Canon.Lemmas.QuantumTrace.SLn.CornerWeb
import Canon.Lemmas.QuantumTrace.SLn.OneWebs
import Canon.Lemmas.QuantumTrace.SLn.TriangleFamily
import Canon.Lemmas.Surface.ModelTriangle

/-!
# Tests of the quantum transport matrices

The compatible paths are counted for small `n`, the corner values are computed for `n = 2`, at
a corner for `n = 3` and for the source's figures with `n = 6`, and satisfy Chekhov and Shapiro's
relations.  Simple arcs are exhibited on the model triangle in both directions.  For every `n ≥ 2`,
ring and parameter some algebra map has the corner values on the arcs of the ideal triangle, and it
sends the source's quantum torus frame to the source's monomials; there is one for `n = 1`, and none
on a cone.
-/

noncomputable section

namespace Skein.TriangleMapSanity

open scoped Manifold ContDiff
open Set Surface IsSLnTriangleMap

/-! ### Paths -/

/-- Membership in the set of records of paths, with decidable conditions. -/
theorem mem_climbingPaths {n : ℕ} (L R : ℕ) (dec : Bool) (p : Fin n → Fin n) :
    p ∈ climbingPaths L R dec ↔
      (∀ d : Fin n, (L ≤ (d : ℕ) ∧ (d : ℕ) < R → 1 ≤ (p d : ℕ) ∧ (p d : ℕ) ≤ d) ∧
        (¬(L ≤ (d : ℕ) ∧ (d : ℕ) < R) → (p d : ℕ) = 0)) ∧
      ∀ d d' : Fin n, L ≤ (d : ℕ) → d < d' → (d' : ℕ) < R →
        if dec then p d' ≤ p d else p d < p d' := by
  simp only [climbingPaths, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · refine fun h => ⟨fun d => ?_, fun d d' hL hlt hR => ?_⟩
    · have hd := h d
      by_cases hc : L ≤ (d : ℕ) ∧ (d : ℕ) < R <;> simp_all
    · have hd := h d
      rw [if_pos ⟨hL, by omega⟩] at hd
      have := hd.2.2 d' hlt hR
      cases dec <;> simpa using this
  · rintro ⟨h, h'⟩ d
    by_cases hc : L ≤ (d : ℕ) ∧ (d : ℕ) < R
    · rw [if_pos hc]
      refine ⟨((h d).1 hc).1, ((h d).1 hc).2, fun d' hlt hR => ?_⟩
      have := h' d d' hc.1 hlt hR
      cases dec <;> simpa using this
    · rw [if_neg hc]
      exact (h d).2 hc

/-- The paths are few: a weakly decreasing record on the lines `2, 3` of the `4`-triangulation can
be chosen in three ways, as can a strictly increasing one, and one on `1, 2` in one way only. -/
theorem card_climbingPaths :
    (climbingPaths (n := 4) 2 4 true).card = 3 ∧ (climbingPaths (n := 4) 2 4 false).card = 3 ∧
      (climbingPaths (n := 3) 1 3 true).card = 1 ∧ (climbingPaths (n := 3) 1 3 false).card = 1 ∧
      (climbingPaths (n := 3) 2 3 true).card = 2 ∧ (climbingPaths (n := 3) 2 2 true).card = 1 := by
  have h : ∀ (n L R : ℕ) (dec : Bool), climbingPaths (n := n) L R dec =
      Finset.univ.filter fun p : Fin n → Fin n =>
        (∀ d : Fin n, (L ≤ (d : ℕ) ∧ (d : ℕ) < R → 1 ≤ (p d : ℕ) ∧ (p d : ℕ) ≤ d) ∧
          (¬(L ≤ (d : ℕ) ∧ (d : ℕ) < R) → (p d : ℕ) = 0)) ∧
        ∀ d d' : Fin n, L ≤ (d : ℕ) → d < d' → (d' : ℕ) < R →
          if dec then p d' ≤ p d else p d < p d' := fun n L R dec => by
    ext p
    simp [mem_climbingPaths]
  simp only [h]
  decide +kernel

/-- Seen from the corner, a weakly decreasing record does not rise and a strictly increasing one
rises. -/
theorem climbingPaths_direction :
    (∀ p ∈ climbingPaths (n := 4) 2 4 true, p 3 ≤ p 2) ∧
      ∀ p ∈ climbingPaths (n := 4) 2 4 false, p 2 < p 3 := by
  simp only [mem_climbingPaths]
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩ <;>
    simpa using hp.2 2 3 (by decide) (by decide) (by decide)

/-! ### Corner values -/

variable {D : Type*} [TopologicalSpace D] {F E' : Type*} [Fintype F]
  {R : Type*} [CommRing R] (w : Rˣ) (τ : IdealTriangulation D F E') (f : F)

/-- The monomial with the given exponents at the small vertices of the face. -/
abbrev faceMonomial {n : ℕ} (k : SmallVertex n → ℤ) : FockGoncharovTorus R w τ n :=
  QuantumTorus.e w (τ.nForm n) (triangleExponent τ f k)

/-- An exponent is checked on the vertices left of a path and on the others. -/
theorem indicator_sub_eq {c : Prop} {h : Decidable c} {x y z : ℤ} :
    @ite _ c h x 0 - z = y ↔ (c → x - z = y) ∧ (¬c → 0 - z = y) := by
  by_cases hc : c <;> simp [hc]

/-- An arc with the same state `s` at both ends has one monomial: `n` at the vertices within
`s` lines of the corner, less the coordinate at the corner. -/
theorem slnCornerValue_self {n : ℕ} (a : Fin 3) (s : Fin n) :
    slnCornerValue w τ f a s s = faceMonomial w τ f fun b =>
      (if n ≤ (s : ℕ) + b.1 a then (n : ℤ) else 0) - b.1 a := by
  have h : climbingPaths (n := n) ((s : ℕ) + 1) ((s : ℕ) + 1) true = {fun _ => ⟨0, s.pos⟩} := by
    ext p
    simp only [mem_climbingPaths, Finset.mem_singleton, funext_iff, Fin.ext_iff]
    exact ⟨fun hp d => (hp.1 d).2 fun h => by omega,
      fun hp => ⟨fun d => ⟨fun h => by omega, fun _ => hp d⟩, fun d d' _ _ _ => by omega⟩⟩
  rw [slnCornerValue, if_pos le_rfl, h, Finset.sum_singleton]
  refine congrArg _ (congrArg _ (funext fun b => ?_))
  have hw : ¬ IsWestOfPath ((s : ℕ) + 1) ((s : ℕ) + 1) (fun _ : Fin n => ⟨0, s.pos⟩) a b := by
    rintro ⟨d, -, h1, h2, -⟩
    omega
  simp [hw]

/-- Arcs with a smaller state at the side `a` than at the side `a + 2` are bad: their value is
`0`, in either direction. -/
theorem slnCornerValue_bad {n : ℕ} (a : Fin 3) {s t : Fin n} (h : s < t) :
    slnCornerValue w τ f a s t = 0 ∧ slnReverseCornerValue w τ f a s t = 0 := by
  simp [slnCornerValue, slnReverseCornerValue, not_le.2 h]

/-- The three good values for `n = 2`: the corner `a` has the neighbours with `b (a + 2) = 0` on
its side `a` and `b (a + 1) = 0` on its side `a + 2`. -/
theorem slnCornerValue_two (a : Fin 3) :
    slnCornerValue w τ f a (0 : Fin 2) 0 = faceMonomial w τ f (fun b => -(b.1 a : ℤ)) ∧
      slnCornerValue w τ f a (1 : Fin 2) 1 = faceMonomial w τ f (fun b => (b.1 a : ℤ)) ∧
      slnCornerValue w τ f a (1 : Fin 2) 0 = faceMonomial w τ f (fun b =>
        if (b.1 a : ℕ) = 0 then 0 else if (b.1 (a + 2) : ℕ) = 0 then 1 else -1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [slnCornerValue_self]
    refine congrArg (faceMonomial w τ f) (funext fun b => ?_)
    revert a b
    decide
  · rw [slnCornerValue_self]
    refine congrArg (faceMonomial w τ f) (funext fun b => ?_)
    revert a b
    decide
  · have h : climbingPaths (n := 2) 1 2 true = {![0, 1]} := by
      ext p
      simp only [mem_climbingPaths, Finset.mem_singleton]
      revert p
      decide
    rw [slnCornerValue, if_pos (by decide)]
    simp only [Fin.val_zero, Fin.val_one, zero_add, Nat.reduceAdd, h, Finset.sum_singleton]
    refine congrArg _ (congrArg _ (funext fun b => ?_))
    rw [indicator_sub_eq, IsWestOfPath]
    revert a b
    decide

/-- The reverse values for `n = 2`. -/
theorem slnReverseCornerValue_two (a : Fin 3) :
    slnReverseCornerValue w τ f a (0 : Fin 2) 0 = faceMonomial w τ f (fun b => -(b.1 a : ℤ)) ∧
      slnReverseCornerValue w τ f a (1 : Fin 2) 1 = faceMonomial w τ f (fun b => (b.1 a : ℤ)) ∧
      slnReverseCornerValue w τ f a (1 : Fin 2) 0 = faceMonomial w τ f (fun b =>
        if (b.1 a : ℕ) = 0 then 0 else if (b.1 (a + 2) : ℕ) = 0 then 1 else -1) := by
  have h : climbingPaths (n := 2) 2 2 false = {![0, 0]} ∧
      climbingPaths (n := 2) 1 1 false = {![0, 0]} ∧
      climbingPaths (n := 2) 1 2 false = {![0, 1]} := by
    refine ⟨?_, ?_, ?_⟩ <;>
    · ext p
      simp only [mem_climbingPaths, Finset.mem_singleton]
      revert p
      decide
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [slnReverseCornerValue, if_pos (by decide)]
    simp only [Fin.val_zero, Fin.val_one, Nat.sub_zero, Nat.reduceSub, h.1, h.2.1, h.2.2,
      Finset.sum_singleton]
    refine congrArg _ (congrArg _ (funext fun b => ?_))
    rw [indicator_sub_eq, IsWestOfPath]
    revert a b
    decide

/-- For `n = 3` the arc at the corner `0` with the states `3` and `2` has two paths, which differ
at the middle vertex. -/
theorem slnCornerValue_three :
    slnCornerValue w τ f 0 (2 : Fin 3) 1 =
      faceMonomial w τ f (fun b => if (b.1 0 : ℕ) = 2 then 1 else if (b.1 0 : ℕ) = 0 then 0
        else if (b.1 2 : ℕ) = 0 then 2 else -1) +
      faceMonomial w τ f (fun b => if (b.1 0 : ℕ) = 2 then 1 else if (b.1 0 : ℕ) = 0 then 0
        else if (b.1 2 : ℕ) ≤ 1 then 2 else -1) := by
  have h : climbingPaths (n := 3) 2 3 true = {![0, 0, 1], ![0, 0, 2]} := by
    ext p
    simp only [mem_climbingPaths, Finset.mem_insert, Finset.mem_singleton]
    revert p
    decide
  rw [slnCornerValue, if_pos (by decide)]
  simp only [Fin.val_one, Fin.val_two, Nat.reduceAdd, h]
  rw [Finset.sum_pair (by decide)]
  congr 1 <;>
  · refine congrArg _ (congrArg _ (funext fun b => ?_))
    rw [indicator_sub_eq, IsWestOfPath]
    revert b
    decide

/-- For `n = 3` the reverse arc at the corner `0` with the states `2` and `1` has two paths, the
one with the states `3` and `1` a single one, which rises. -/
theorem slnReverseCornerValue_three :
    slnReverseCornerValue w τ f 0 (1 : Fin 3) 0 =
      faceMonomial w τ f (fun b => if (b.1 0 : ℕ) = 2 then -1 else if (b.1 0 : ℕ) = 0 then 0
        else if (b.1 2 : ℕ) = 0 then 1 else -2) +
      faceMonomial w τ f (fun b => if (b.1 0 : ℕ) = 2 then -1 else if (b.1 0 : ℕ) = 0 then 0
        else if (b.1 2 : ℕ) ≤ 1 then 1 else -2) ∧
    slnReverseCornerValue w τ f 0 (2 : Fin 3) 0 =
      faceMonomial w τ f (fun b => if (b.1 0 : ℕ) = 0 then 0 else if (b.1 0 : ℕ) = 1 then
        (if (b.1 2 : ℕ) ≤ 1 then 1 else -2) else if (b.1 2 : ℕ) = 0 then 2 else -1) := by
  have h₁ : climbingPaths (n := 3) 2 3 false = {![0, 0, 1], ![0, 0, 2]} := by
    ext p
    simp only [mem_climbingPaths, Finset.mem_insert, Finset.mem_singleton]
    revert p
    decide
  have h₂ : climbingPaths (n := 3) 1 3 false = {![0, 1, 2]} := by
    ext p
    simp only [mem_climbingPaths, Finset.mem_singleton]
    revert p
    decide
  refine ⟨?_, ?_⟩
  · rw [slnReverseCornerValue, if_pos (by decide)]
    simp only [Fin.val_zero, Fin.val_one, Nat.sub_zero, Nat.reduceSub, h₁]
    rw [Finset.sum_pair (by decide)]
    congr 1 <;>
    · refine congrArg _ (congrArg _ (funext fun b => ?_))
      rw [indicator_sub_eq, IsWestOfPath]
      revert b
      decide
  · rw [slnReverseCornerValue, if_pos (by decide)]
    simp only [Fin.val_zero, Fin.val_two, Nat.sub_zero, Nat.reduceSub, h₂, Finset.sum_singleton]
    refine congrArg _ (congrArg _ (funext fun b => ?_))
    rw [indicator_sub_eq, IsWestOfPath]
    revert b
    decide

/-- Two descriptions of the vertices left of a path give the same exponents. -/
theorem indicator_sub_congr {c d : Prop} {h : Decidable c} {h' : Decidable d} (e : c ↔ d)
    {x z : ℤ} : @ite _ c h x 0 - z = @ite _ d h' x 0 - z := by
  by_cases hd : d <;> simp [e, hd]

/-- **The paths of the source's figures**, where `n = 6`.  The arc with the states `4` and `2` has
three paths, which climb through an edge of the third line and one of the second; the figure shows
the second of them.  The reverse arc with the states `2` and `1` has five paths, which climb through
one of the edges of the fifth line; the figure shows the third. -/
theorem slnCornerValue_six (a : Fin 3) :
    slnCornerValue w τ f a (3 : Fin 6) 1 =
      ([(1, 1), (1, 2), (2, 2)].map fun p : ℕ × ℕ => faceMonomial w τ f fun b =>
        (if (b.1 a : ℕ) = 5 ∨ (b.1 a : ℕ) = 4 ∧ (b.1 (a + 2) : ℕ) < p.2 ∨
          (b.1 a : ℕ) = 3 ∧ (b.1 (a + 2) : ℕ) < p.1 then 6 else 0) - (b.1 a : ℤ)).sum ∧
    slnReverseCornerValue w τ f a (1 : Fin 6) 0 =
      ([1, 2, 3, 4, 5].map fun p : ℕ => faceMonomial w τ f fun b =>
        (if (b.1 a : ℕ) = 0 ∨ (b.1 a : ℕ) = 1 ∧ (b.1 (a + 2) : ℕ) < p then 6 else 0) -
          (6 - (b.1 a : ℤ))).sum := by
  have hb : ∀ b : SmallVertex 6, (b.1 a : ℕ) < 6 := fun b => (b.1 a).2
  constructor
  · have h : climbingPaths (n := 6) 2 4 true =
        {![0, 0, 1, 1, 0, 0], ![0, 0, 2, 1, 0, 0], ![0, 0, 2, 2, 0, 0]} := by
      ext p
      simp only [mem_climbingPaths, Finset.mem_insert, Finset.mem_singleton, funext_iff,
        Fin.forall_fin_succ, Fin.ext_iff, Fin.lt_def, Fin.le_def]
      simp
      omega
    rw [slnCornerValue, if_pos (by decide)]
    simp only [show ((1 : Fin 6) : ℕ) + 1 = 2 from rfl, show ((3 : Fin 6) : ℕ) + 1 = 4 from rfl, h]
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_)
    all_goals
      refine congrArg _ (congrArg _ (funext fun b => indicator_sub_congr ?_))
      have := hb b
      simp [IsWestOfPath, Fin.exists_fin_succ]
      omega
  · have h : climbingPaths (n := 6) 5 6 false = {![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 2],
        ![0, 0, 0, 0, 0, 3], ![0, 0, 0, 0, 0, 4], ![0, 0, 0, 0, 0, 5]} := by
      ext p
      simp only [mem_climbingPaths, Finset.mem_insert, Finset.mem_singleton, funext_iff,
        Fin.forall_fin_succ, Fin.ext_iff, Fin.lt_def, Fin.le_def]
      simp
      omega
    rw [slnReverseCornerValue, if_pos (by decide)]
    simp only [show 6 - ((1 : Fin 6) : ℕ) = 5 from rfl, show 6 - ((0 : Fin 6) : ℕ) = 6 from rfl, h]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_
      (congrArg₂ (· + ·) ?_ ?_)))
    all_goals
      refine congrArg _ (congrArg _ (funext fun b => indicator_sub_congr ?_))
      have := hb b
      simp [IsWestOfPath, Fin.exists_fin_succ]
      omega

/-- **Chekhov and Shapiro's theorem**, first part: in the torus of one triangle the values on the
arcs at a corner form a quantum matrix of determinant `1`, in either direction. -/
theorem isQMatrix_slnCornerValue (hf : ∀ g, g = f) (hside : Function.Injective (τ.side f)) {n : ℕ}
    (hn : 0 < n) (a : Fin 3) :
    QuantumGroup.IsQMatrix (w ^ (2 * n ^ 2))⁻¹ (fun s t : Fin n => slnCornerValue w τ f a s t) ∧
      QuantumGroup.qdet (w ^ (2 * n ^ 2))⁻¹ (fun s t : Fin n => slnCornerValue w τ f a s t) = 1 ∧
      QuantumGroup.IsQMatrix (w ^ (2 * n ^ 2))⁻¹
        (fun t s : Fin n => slnReverseCornerValue w τ f a s t) := by
  have hz := SLnTriangle.isQuiverFamily_triangleExponent (n := n) w τ f hf
    (τ.smallVertex_injective hside)
  have h : (fun s t : Fin n => slnCornerValue w τ f a s t) = _ := funext fun s => funext fun t =>
    SLnTriangle.slnCornerValue_eq_topMatrix w τ f a s t
  have h' : (fun t s : Fin n => slnReverseCornerValue w τ f a s t) = _ := funext fun t =>
    funext fun s => SLnTriangle.slnReverseCornerValue_eq_bottomMatrix w τ f a s t
  rw [h, h', ← SLnTriangle.qParam_eq_pow]
  exact ⟨SLnTriangle.isQMatrix_topMatrix (hz.isMonomialFamily a) hn,
    SLnTriangle.qdet_topMatrix (hz.isMonomialFamily a) hn _,
    SLnTriangle.isQMatrix_bottomMatrix (hz.isMonomialFamily (a + 1)) hn⟩

/-- **Chekhov and Shapiro's theorem**, the braided relations: the values on the arcs at one corner
and those on the reverse arcs at the next commute up to the `R`-matrix, with `q = w^(2 n²)`. -/
theorem slnCornerValue_mul_slnReverseCornerValue (hf : ∀ g, g = f)
    (hside : Function.Injective (τ.side f)) {n : ℕ} (a : Fin 3) (i j k l : Fin n) :
    slnCornerValue w τ f a i j * slnReverseCornerValue w τ f (a + 2) l k =
      ((w ^ (2 * n))⁻¹ : Rˣ) •
        ((if j = l then w ^ (2 * n ^ 2) else 1 : Rˣ) •
            (slnReverseCornerValue w τ f (a + 2) l k * slnCornerValue w τ f a i j) +
          if j < l then ((w ^ (2 * n ^ 2) : Rˣ) - ((w ^ (2 * n ^ 2))⁻¹ : Rˣ) : R) •
            (slnReverseCornerValue w τ f (a + 2) j k * slnCornerValue w τ f a i l) else 0) := by
  obtain rfl | hn : n = 1 ∨ 1 < n := by have := i.pos; omega
  · have h : w ^ (2 * 1) = w ^ (2 * 1 ^ 2) := rfl
    simp only [slnCornerValue_of_one, slnReverseCornerValue_of_one, Subsingleton.elim j l, if_true,
      lt_irrefl, if_false, add_zero, mul_one, h, inv_smul_smul]
  have ha : a + 2 + 1 = a := by revert a; decide
  have hy := (SLnTriangle.isQuiverFamily_triangleExponent (n := n) w τ f hf
    (τ.smallVertex_injective hside)).isMonomialFamily a
  have hpow : w ^ ((2 * n ^ 2 : ℤ) - 2 * n) = (w ^ (2 * n))⁻¹ * w ^ (2 * n ^ 2) := by
    rw [zpow_sub, mul_comm]
    norm_cast
  have hpow' : w ^ (-(2 * n : ℤ)) = (w ^ (2 * n))⁻¹ := by
    rw [zpow_neg]
    norm_cast
  have hrel := fun {j l : Fin n} (h : j < l) =>
    SLnTriangle.topMatrix_bottomMatrix_relations hy (zero_lt_one.trans hn) i k h
  simp only [hpow, hpow', SLnTriangle.qParam_eq_pow, ← Units.smul_def] at hrel
  simp only [SLnTriangle.slnCornerValue_eq_topMatrix,
    SLnTriangle.slnReverseCornerValue_eq_bottomMatrix, ha]
  rcases lt_trichotomy j l with h | rfl | h
  · rw [if_neg h.ne, if_pos h, one_smul, (hrel h).2.2.2, (hrel h).2.2.1, smul_add, smul_comm]
  · rw [if_pos rfl, if_neg (lt_irrefl j), add_zero, smul_smul]
    obtain ⟨l, hl⟩ : ∃ l : Fin n, l ≠ j := by
      have := Fin.nontrivial_iff_two_le.2 hn
      exact exists_ne j
    rcases hl.lt_or_gt with h | h
    · exact (hrel h).2.1
    · exact (hrel h).1
  · rw [if_neg h.ne', if_neg h.not_gt, one_smul, add_zero]
    exact (hrel h).2.2.1

/-- **Chekhov and Shapiro's theorem**, second part: the values on the reverse arcs at one corner are
those of the turns around the other two. -/
theorem slnReverseCornerValue_eq_sum (hf : ∀ g, g = f) (hside : Function.Injective (τ.side f))
    {n : ℕ} (a : Fin 3) (s t : Fin n) :
    slnReverseCornerValue w τ f a s t = ∑ i : Fin n, (SLnSkein.wallConst (w ^ n) i : R) •
      (slnCornerValue w τ f (a + 2) t i.rev * slnCornerValue w τ f (a + 1) i s) := by
  have hz := SLnTriangle.isQuiverFamily_triangleExponent (n := n) w τ f hf
    (τ.smallVertex_injective hside)
  rw [SLnTriangle.slnReverseCornerValue_eq_bottomMatrix,
    SLnTriangle.bottomMatrix_eq_sum (hz.isMonomialFamily (a + 1)) s.pos,
    SLnTriangle.cornerFamily_comp_rotate, show a + 1 + 1 = a + 2 by rw [add_assoc]; rfl]
  simp only [SLnTriangle.slnCornerValue_eq_topMatrix]

/-! ### The matrix `K` -/

/-- Every small vertex `v` has one row in Lê and Yu's matrix `K`: some rotation brings any vertex
into the position of the formula, and where several do the values agree. -/
theorem existsUnique_row {n : ℕ} (v : SmallVertex n) : ∃! K : SmallVertex n → ℤ,
    ∀ (b : SmallVertex n) (m : Fin 3), b.1 m ≤ v.1 m → v.1 (m + 2) ≤ b.1 (m + 2) →
      K b = v.1 (m + 2) * b.1 (m + 1) + v.1 (m + 1) * b.1 m + b.1 m * v.1 (m + 2) := by
  refine ⟨_, fun b m h h' => FurtherTheory.TriangleFrame.add_eq_row 0 m v b h h', fun K hK => ?_⟩
  funext b
  obtain ⟨m, h, h'⟩ := FurtherTheory.TriangleFrame.exists_rotation v b
  rw [hK b m h h', FurtherTheory.TriangleFrame.add_eq_row 0 m v b h h']

/-- At the vertices `b` of a side the row of `v` is `n` times the pairing of two fundamental
weights, `n min(i, i') - i i'`. -/
theorem row_side {n : ℕ} {v : SmallVertex n} {K : SmallVertex n → ℤ}
    (hK : ∀ (b : SmallVertex n) (m : Fin 3), b.1 m ≤ v.1 m → v.1 (m + 2) ≤ b.1 (m + 2) →
      K b = v.1 (m + 2) * b.1 (m + 1) + v.1 (m + 1) * b.1 m + b.1 m * v.1 (m + 2))
    (a : Fin 3) (b : SmallVertex n) (hb : (b.1 (a + 1) : ℕ) = 0) :
    K b = n * min (v.1 a : ℤ) (b.1 a) - v.1 a * b.1 a := by
  obtain ⟨h1, h2, -, -⟩ := FurtherTheory.TriangleFrame.add_one_add a
  have hv := FurtherTheory.TriangleFrame.coord_sum a v
  have hs := FurtherTheory.TriangleFrame.coord_sum a b
  have hv' : (v.1 a : ℤ) + v.1 (a + 1) + v.1 (a + 2) = n := by exact_mod_cast hv
  have hs' : (b.1 a : ℤ) + b.1 (a + 1) + b.1 (a + 2) = n := by exact_mod_cast hs
  have hb' : ((b.1 (a + 1) : ℕ) : ℤ) = 0 := by exact_mod_cast hb
  rcases le_total (b.1 a) (v.1 a) with h | h
  · rw [hK b a h (Fin.le_def.2 (by have := Fin.le_def.1 h; omega)),
      min_eq_right (by exact_mod_cast Fin.le_def.1 h), hb']
    linear_combination (b.1 a : ℤ) * hv'
  · rw [hK b (a + 1) (Fin.le_def.2 (by omega)) (by rwa [h2]), h1, h2, hb',
      min_eq_left (by exact_mod_cast Fin.le_def.1 h)]
    linear_combination (v.1 a : ℤ) * hs' - (v.1 a : ℤ) * hb'

/-! ### Simple arcs -/

/-- The model triangle, and an arc around each of its corners in both directions, with any
states. -/
theorem exists_isSimpleArc (n : ℕ) (a : Fin 3) (s t : Fin n) :
    ∃ W W' : FramedWeb (𝓡∂ 2) ModelTriangle.{0} n,
      W.IsSimpleArc
        (ModelTriangle.triangulation.{0}.edgeSet (ModelTriangle.triangulation.{0}.side () a))
        (ModelTriangle.triangulation.{0}.edgeSet
          (ModelTriangle.triangulation.{0}.side () (a + 2))) s t ∧
      W'.IsSimpleArc
        (ModelTriangle.triangulation.{0}.edgeSet (ModelTriangle.triangulation.{0}.side () (a + 2)))
        (ModelTriangle.triangulation.{0}.edgeSet (ModelTriangle.triangulation.{0}.side () a)) t s ∧
      (∃ p ∈ W.states s, p.1 ∈ ModelTriangle.triangulation.{0}.edgeSet
        (ModelTriangle.triangulation.{0}.side () a)) ∧ W.vertices = ∅ := by
  have hside : ∀ f, Function.Injective (modelTriangleSide.{0} f) := fun _ _ _ h => h
  have hinj : Function.Injective fun p : PUnit.{1} × Fin 3 => modelTriangleSide.{0} p.1 p.2 :=
    fun p q h => Prod.ext (Subsingleton.elim _ _) h
  have hk : a + 2 + 1 = a := by revert a; decide
  obtain ⟨γ, hγ, h0, h1, hi, hv⟩ :=
    exists_isWebParam_corner hinj PUnit.unit (a + 2) n false
  obtain ⟨γ', hγ', h0', h1', hi', hv'⟩ :=
    exists_isWebParam_corner hinj PUnit.unit (a + 2) n true
  simp only [cond_true, cond_false, hk] at h0 h1 h0' h1'
  have hmem : ∀ (k : Fin 3) (h : sideAt k (1 / 2) ∈ idealTriangle),
      IdealRealization.mk modelTriangleSide PUnit.unit ⟨sideAt k (1 / 2), h⟩ ∈
        ModelTriangle.triangulation.{0}.edgeSet (ModelTriangle.triangulation.{0}.side () k) :=
    fun k h => ⟨(), k, ⟨sideAt k (1 / 2), h⟩, rfl, sideAt_add_two k _,
      ModelTriangle.triangulation_faceMap _⟩
  have hbd : ∀ (k : Fin 3) (h : sideAt k (1 / 2) ∈ idealTriangle),
      IdealRealization.mk modelTriangleSide.{0} PUnit.unit ⟨sideAt k (1 / 2), h⟩ ∈
        (𝓡∂ 2).boundary ModelTriangle := fun k h =>
    (IdealRealization.mk_mem_boundary_iff_of_injective hside _ _).2 ⟨k + 2, sideAt_add_two k _⟩
  refine ⟨⟨_, _, _, 0, 1, _, _, fun _ b => bif b then t else s, hγ, rfl, rfl, rfl⟩,
    ⟨_, _, _, 0, 1, _, _, fun _ b => bif b then s else t, hγ', rfl, rfl, rfl⟩,
    ⟨γ, hγ, rfl, rfl, rfl, h0 ▸ hmem _ _, h1 ▸ hmem _ _, hi, hv⟩,
    ⟨γ', hγ', rfl, rfl, rfl, h0' ▸ hmem _ _, h1' ▸ hmem _ _, hi', hv'⟩,
    ⟨(γ 0).proj, ⟨h0 ▸ hbd _ _, (0, false), rfl, rfl⟩, h0 ▸ hmem _ _⟩, ?_⟩
  refine eq_empty_iff_forall_notMem.2 ?_
  rintro _ ⟨hp, ⟨i, b⟩, rfl⟩
  rw [← (𝓡∂ 2).compl_boundary] at hp
  cases b <;> refine hp ?_
  · exact h0 ▸ hbd _ _
  · exact h1 ▸ hbd _ _

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H D] [IsManifold I ∞ D]

omit [FiniteDimensional ℝ E] in
/-- The empty web is no arc. -/
theorem not_isSimpleArc_empty {n : ℕ} (A B : Set D) (s t : Fin n) :
    ¬ (∅ : FramedWeb I D n).IsSimpleArc A B s t := by
  rintro ⟨γ, -, hfr, -⟩
  exact (Set.ext_iff.1 hfr _).2 (Or.inr (mem_iUnion.2
    ⟨0, 0, by simp, 1, 1, 0, one_pos, one_pos, rfl⟩))

omit [FiniteDimensional ℝ E] in
/-- An arc carries no other state than its two. -/
theorem states_of_isSimpleArc {n : ℕ} {W : FramedWeb I D n} {A B : Set D} {s t k : Fin n}
    (h : W.IsSimpleArc A B s t) (hs : k ≠ s) (ht : k ≠ t) : W.states k = ∅ := by
  obtain ⟨γ, -, -, -, hst, -⟩ := h
  rw [hst]
  refine eq_empty_iff_forall_notMem.2 ?_
  rintro p ⟨-, ⟨i, b⟩, -, hb⟩
  cases b
  exacts [hs hb.symm, ht hb.symm]

omit [FiniteDimensional ℝ E] in
/-- An arc with two different states leaves from its first side: it is no arc from a boundary set
disjoint from that side. -/
theorem not_isSimpleArc_of_disjoint {n : ℕ} {W : FramedWeb I D n} {A B A' : Set D} {s t : Fin n}
    (hA : Disjoint A A') (h : W.IsSimpleArc A B s t) (hst : s ≠ t)
    (hbd : A' ⊆ I.boundary D) : ¬ W.IsSimpleArc A' B s t := by
  obtain ⟨γ, -, -, -, hw, h0, h1, -⟩ := h
  rintro ⟨γ', -, -, -, hw', h0', -⟩
  have hp : (γ' 0).proj ∈ W.states s := hw' ▸ ⟨hbd h0', (0, false), rfl, rfl⟩
  rw [hw] at hp
  obtain ⟨-, ⟨i, b⟩, hb, hs⟩ := hp
  cases b
  · exact Set.disjoint_left.1 hA h0 (by rw [show (γ 0).proj = (γ' 0).proj from hb]; exact h0')
  · exact hst hs.symm

/-! ### The values on the arcs -/

variable {o : Manifold.Orientation I D} {n : ℕ}
  {φ : StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w τ n}

/-- The value on bad arcs of both directions is `0`. -/
theorem hasArcValues_bad (hφ : HasArcValues w τ f φ) (a : Fin 3) {s t : Fin n} (h : s < t)
    (W : FramedWeb I D n)
    (hW : W.IsSimpleArc (τ.edgeSet (τ.side f a)) (τ.edgeSet (τ.side f (a + 2))) s t ∨
      W.IsSimpleArc (τ.edgeSet (τ.side f (a + 2))) (τ.edgeSet (τ.side f a)) t s) :
    φ (StatedSLnSkein.mk o R (w ^ n) W) = 0 := by
  rcases hW with hW | hW
  · exact ((hφ.2 a s t W).1 hW).trans (slnCornerValue_bad w τ f a h).1
  · exact ((hφ.2 a s t W).2 hW).trans (slnCornerValue_bad w τ f a h).2

/-- A triangle map kills bad arcs of both directions. -/
theorem isSLnTriangleMap_bad (hφ : IsSLnTriangleMap w τ f φ) (a : Fin 3) {s t : Fin n} (h : s < t)
    (W : FramedWeb I D n)
    (hW : W.IsSimpleArc (τ.edgeSet (τ.side f a)) (τ.edgeSet (τ.side f (a + 2))) s t ∨
      W.IsSimpleArc (τ.edgeSet (τ.side f (a + 2))) (τ.edgeSet (τ.side f a)) t s) :
    φ (StatedSLnSkein.mk o R (w ^ n) W) = 0 :=
  hasArcValues_bad w τ f hφ.2 a h W hW

/-- For `n = 2` the arcs at the corner `a` go to one monomial each: with the states `1, 1` to that
of minus the coordinate at `a`, with `2, 2` to its inverse, and with `2, 1` to the monomial with
`-1` on one of the two sides at the corner and `1` on the other; so in both directions. -/
theorem apply_cornerArc_two {φ : StatedSLnSkein 2 o R (w ^ 2) →ₐ[R] FockGoncharovTorus R w τ 2}
    (hφ : HasArcValues w τ f φ) (a : Fin 3) (W : FramedWeb I D 2) :
    (W.IsSimpleArc (τ.edgeSet (τ.side f a)) (τ.edgeSet (τ.side f (a + 2))) 0 0 →
      φ (StatedSLnSkein.mk o R (w ^ 2) W) = faceMonomial w τ f fun b => -(b.1 a : ℤ)) ∧
    (W.IsSimpleArc (τ.edgeSet (τ.side f a)) (τ.edgeSet (τ.side f (a + 2))) 1 1 →
      φ (StatedSLnSkein.mk o R (w ^ 2) W) = faceMonomial w τ f fun b => (b.1 a : ℤ)) ∧
    (W.IsSimpleArc (τ.edgeSet (τ.side f a)) (τ.edgeSet (τ.side f (a + 2))) 1 0 →
      φ (StatedSLnSkein.mk o R (w ^ 2) W) = faceMonomial w τ f fun b =>
        if (b.1 a : ℕ) = 0 then 0 else if (b.1 (a + 2) : ℕ) = 0 then 1 else -1) ∧
    (W.IsSimpleArc (τ.edgeSet (τ.side f (a + 2))) (τ.edgeSet (τ.side f a)) 0 1 →
      φ (StatedSLnSkein.mk o R (w ^ 2) W) = faceMonomial w τ f fun b =>
        if (b.1 a : ℕ) = 0 then 0 else if (b.1 (a + 2) : ℕ) = 0 then 1 else -1) :=
  ⟨fun h => ((hφ.2 a 0 0 W).1 h).trans (slnCornerValue_two w τ f a).1,
    fun h => ((hφ.2 a 1 1 W).1 h).trans (slnCornerValue_two w τ f a).2.1,
    fun h => ((hφ.2 a 1 0 W).1 h).trans (slnCornerValue_two w τ f a).2.2,
    fun h => ((hφ.2 a 1 0 W).2 h).trans (slnReverseCornerValue_two w τ f a).2.2⟩

/-- For `n = 3` the arc at the corner `0` with the states `3, 2` goes to the sum of two monomials,
one for each compatible path. -/
theorem apply_cornerArc_three {φ : StatedSLnSkein 3 o R (w ^ 3) →ₐ[R] FockGoncharovTorus R w τ 3}
    (hφ : HasArcValues w τ f φ) (W : FramedWeb I D 3)
    (hW : W.IsSimpleArc (τ.edgeSet (τ.side f 0)) (τ.edgeSet (τ.side f (0 + 2))) 2 1) :
    φ (StatedSLnSkein.mk o R (w ^ 3) W) =
      faceMonomial w τ f (fun b => if (b.1 0 : ℕ) = 2 then 1 else if (b.1 0 : ℕ) = 0 then 0
        else if (b.1 2 : ℕ) = 0 then 2 else -1) +
      faceMonomial w τ f (fun b => if (b.1 0 : ℕ) = 2 then 1 else if (b.1 0 : ℕ) = 0 then 0
        else if (b.1 2 : ℕ) ≤ 1 then 2 else -1) :=
  ((hφ.2 0 2 1 W).1 hW).trans (slnCornerValue_three w τ f)

/-- Where two sides are glued, as on the square cut by a diagonal or a folded triangle, no
homomorphism has these values. -/
theorem not_hasArcValues_glued {g : F} {k l : Fin 3} {g' : F} (hne : (g, k) ≠ (g', l))
    (he : τ.side g k = τ.side g' l) : ¬ HasArcValues w τ f φ :=
  fun hφ => hne (hφ.1 he)

/-- The character that multiplies the monomial with the exponents `k` by `c` to the sum of `k`. -/
def scale (c : Rˣ) : FockGoncharovTorus R w τ n →ₐ[R] FockGoncharovTorus R w τ n :=
  QuantumTorus.lift
    (fun k => ((c ^ (∑ v, k v) : Rˣ) : R) • QuantumTorus.e w (τ.nForm n) k)
    (fun k l => by
      simp only [smul_mul_smul_comm, QuantumTorus.e_mul_e, smul_smul, Pi.add_apply,
        Finset.sum_add_distrib, zpow_add, Units.val_mul]
      congr 1
      ring)
    (by simp [QuantumTorus.e_zero])

end

/-- At every corner of the model triangle there is an arc that carries the state `s` on the first
side, and when `s` is below the state `t` of the other end its value is `0`. -/
theorem exists_cornerArc_tail_state (n : ℕ) (a : Fin 3) (s t : Fin n) :
    ∃ W : FramedWeb (𝓡∂ 2) ModelTriangle.{0} n,
      W.IsSimpleArc
        (ModelTriangle.triangulation.{0}.edgeSet (ModelTriangle.triangulation.{0}.side () a))
        (ModelTriangle.triangulation.{0}.edgeSet (ModelTriangle.triangulation.{0}.side () (a + 2)))
        s t ∧
      (∃ p ∈ W.states s, p.1 ∈ ModelTriangle.triangulation.{0}.edgeSet
        (ModelTriangle.triangulation.{0}.side () a)) ∧
      ∀ (o : Manifold.Orientation (𝓡∂ 2) ModelTriangle.{0}) (w : ℚˣ)
        (φ : StatedSLnSkein n o ℚ (w ^ n) →ₐ[ℚ]
          FockGoncharovTorus ℚ w ModelTriangle.triangulation.{0} n),
        HasArcValues w ModelTriangle.triangulation.{0} () φ → s < t →
          φ (StatedSLnSkein.mk o ℚ (w ^ n) W) = 0 := by
  obtain ⟨W, -, hW, -, hp, -⟩ := exists_isSimpleArc n a s t
  exact ⟨W, hW, hp, fun o w φ hφ h => hasArcValues_bad w _ () hφ a h W (Or.inl hW)⟩

/-- For `n = 3` the arcs with the states `3` and `1` cross two lines.  On the model triangle the
forward arc has the one path that stays at the first position and the reverse arc the one that
climbs, and the value of each arc is its monomial. -/
theorem apply_longArc_three (w : ℚˣ) :
    slnCornerValue w ModelTriangle.triangulation.{0} () 0 (2 : Fin 3) 0 =
      QuantumTorus.e w (ModelTriangle.triangulation.{0}.nForm 3)
        (triangleExponent ModelTriangle.triangulation.{0} () fun b : SmallVertex 3 =>
          if (b.1 0 : ℕ) = 0 then 0 else if (b.1 2 : ℕ) = 0 then 3 - (b.1 0 : ℤ)
            else -(b.1 0 : ℤ)) ∧
    ∀ φ : StatedSLnSkein 3 ModelTriangle.orientation.{0} ℚ (w ^ 3) →ₐ[ℚ]
        FockGoncharovTorus ℚ w ModelTriangle.triangulation.{0} 3,
      HasArcValues w ModelTriangle.triangulation.{0} () φ →
      ∀ W : FramedWeb (𝓡∂ 2) ModelTriangle.{0} 3,
        (W.IsSimpleArc
            (ModelTriangle.triangulation.{0}.edgeSet (ModelTriangle.triangulation.{0}.side () 0))
            (ModelTriangle.triangulation.{0}.edgeSet
              (ModelTriangle.triangulation.{0}.side () (0 + 2))) 2 0 →
          φ (StatedSLnSkein.mk ModelTriangle.orientation.{0} ℚ (w ^ 3) W) =
            QuantumTorus.e w (ModelTriangle.triangulation.{0}.nForm 3)
              (triangleExponent ModelTriangle.triangulation.{0} () fun b : SmallVertex 3 =>
                if (b.1 0 : ℕ) = 0 then 0 else if (b.1 2 : ℕ) = 0 then 3 - (b.1 0 : ℤ)
                  else -(b.1 0 : ℤ))) ∧
        (W.IsSimpleArc
            (ModelTriangle.triangulation.{0}.edgeSet
              (ModelTriangle.triangulation.{0}.side () (0 + 2)))
            (ModelTriangle.triangulation.{0}.edgeSet (ModelTriangle.triangulation.{0}.side () 0))
            0 2 →
          φ (StatedSLnSkein.mk ModelTriangle.orientation.{0} ℚ (w ^ 3) W) =
            QuantumTorus.e w (ModelTriangle.triangulation.{0}.nForm 3)
              (triangleExponent ModelTriangle.triangulation.{0} () fun b : SmallVertex 3 =>
                if (b.1 0 : ℕ) = 0 then 0 else if (b.1 0 : ℕ) = 1 then
                  (if (b.1 2 : ℕ) ≤ 1 then 1 else -2)
                  else if (b.1 2 : ℕ) = 0 then 2 else -1)) := by
  have h : climbingPaths (n := 3) 1 3 true = {![0, 1, 1]} := by
    ext p
    simp only [mem_climbingPaths, Finset.mem_singleton]
    revert p
    decide
  refine ⟨?hv, fun φ hφ W => ⟨fun hW => ((hφ.2 0 2 0 W).1 hW).trans ?hv,
    fun hW => ((hφ.2 0 2 0 W).2 hW).trans (slnReverseCornerValue_three w _ ()).2⟩⟩
  rw [slnCornerValue, if_pos (by decide)]
  simp only [Fin.val_zero, Fin.val_two, zero_add, Nat.reduceAdd, h, Finset.sum_singleton]
  refine congrArg _ (congrArg _ (funext fun b => ?_))
  rw [indicator_sub_eq, IsWestOfPath]
  revert b
  decide

/-- The exponent of a function on the small vertices of the model triangle has the value of
that function at each vertex, not its negative or the value at another vertex. -/
theorem triangleExponent_smallVertex {n : ℕ} (k : SmallVertex n → ℤ) (b : SmallVertex n) :
    triangleExponent ModelTriangle.triangulation.{0} () k
      (ModelTriangle.triangulation.{0}.smallVertex () b) = k b := by
  have h := ModelTriangle.triangulation.{0}.smallVertex_injective (n := n) (f := ())
    fun _ _ h => h
  simp [triangleExponent, h.eq_iff]

/-- For `n = 2` the value of the arc at the corner `a` with the states `2, 2` is the monomial whose
exponent at every small vertex of the surface is its coordinate at `a`: a function on the small
vertices of the face is read at the vertices of the surface with its own sign. -/
theorem apply_selfArc_two_smallVertex :
    (∀ (k : SmallVertex 2 → ℤ) (b : SmallVertex 2),
      triangleExponent ModelTriangle.triangulation.{0} () k
        (ModelTriangle.triangulation.{0}.smallVertex () b) = k b) ∧
    ∀ {o : Manifold.Orientation (𝓡∂ 2) ModelTriangle.{0}} (w : ℚˣ)
      (φ : StatedSLnSkein 2 o ℚ (w ^ 2) →ₐ[ℚ]
        FockGoncharovTorus ℚ w ModelTriangle.triangulation.{0} 2),
      HasArcValues w ModelTriangle.triangulation.{0} () φ →
      ∀ (a : Fin 3) (W : FramedWeb (𝓡∂ 2) ModelTriangle.{0} 2),
        W.IsSimpleArc
          (ModelTriangle.triangulation.{0}.edgeSet (ModelTriangle.triangulation.{0}.side () a))
          (ModelTriangle.triangulation.{0}.edgeSet
            (ModelTriangle.triangulation.{0}.side () (a + 2))) 1 1 →
        ∀ g : ModelTriangle.triangulation.{0}.smallVertices 2 → ℤ,
          (∀ b, g (ModelTriangle.triangulation.{0}.smallVertex () b) = (b.1 a : ℤ)) →
          φ (StatedSLnSkein.mk o ℚ (w ^ 2) W) =
            QuantumTorus.e w (ModelTriangle.triangulation.{0}.nForm 2) g := by
  refine ⟨triangleExponent_smallVertex, fun w φ hφ a W hW g hg => ?_⟩
  rw [(apply_cornerArc_two w _ () hφ a W).2.1 hW]
  refine congrArg (QuantumTorus.e w _) (funext fun u => ?_)
  obtain ⟨⟨f, b⟩, hb⟩ := u.2
  obtain rfl : u = ModelTriangle.triangulation.{0}.smallVertex () b := Subtype.ext hb.symm
  rw [triangleExponent_smallVertex, hg]

/-- For `n = 1` the map that sends every web to `1` has these values. -/
theorem exists_hasArcValues_one (w : ℚˣ) :
    ∃ φ, HasArcValues (n := 1) (o := ModelTriangle.orientation.{0}) w
      ModelTriangle.triangulation.{0} () φ := by
  obtain ⟨ε, hε⟩ := StatedSLnSkein.exists_algHom_mk_eq_one ModelTriangle.orientation.{0} (w ^ 1)
  refine ⟨(Algebra.ofId ℚ _).comp ε, fun p q h => Prod.ext rfl h, fun a s t W => ?_⟩
  simp only [AlgHom.comp_apply, hε, map_one, slnCornerValue_of_one, slnReverseCornerValue_of_one,
    implies_true, and_self]

/-- The two sides `0` and `2` glued. -/
def coneSide : Unit → Fin 3 → Fin 2 := fun _ => ![0, 1, 0]

theorem fact_coneSide : Fact (SideLeTwo coneSide) := ⟨by unfold SideLeTwo; decide⟩

attribute [local instance] fact_coneSide

/-- The cone. -/
def cone : IdealTriangulation (IdealRealization coneSide) Unit (Fin 2) :=
  IdealTriangulation.ofSide coneSide (by decide) Fact.out

/-- On a triangle with two glued sides no map has these values. -/
theorem not_hasArcValues_cone
    (φ : StatedSLnSkein 1 (IdealRealization.orientation (side := coneSide)) ℚ ((1 : ℚˣ) ^ 1) →ₐ[ℚ]
      FockGoncharovTorus ℚ 1 cone 1) : ¬ HasArcValues 1 cone () φ := fun h =>
  absurd (@h.1 ((), 0) ((), 2) rfl) (by simp)

/-- **The quantum torus frame of p.57**: for every `n ≥ 2`, ring and parameter some map on the model
triangle has the values on the arcs, and it sends the element of every small vertex `v` to the
monomial of the row of `v` in `K`.  If `v` has the coordinates `i`, `j`, `k` at the corners `a`,
`a + 2`, `a + 1`, the element is `q^(-jk/(2n))` times the minor of the arcs at the corner `a + 2`
with the `j` highest states at both ends and that of the reverse arcs at the corner `a` with the
states `i + 1, …, i + k` at the tails and the `k` highest at the heads. -/
theorem exists_hasArcValues_frame {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n) (w : Rˣ) :
    ∃ φ, HasArcValues (n := n) (o := ModelTriangle.orientation.{0}) w
        ModelTriangle.triangulation.{0} () φ ∧
      ∀ (a : Fin 3) (v : SmallVertex n)
        (C C' : Fin n → Fin n → FramedWeb (𝓡∂ 2) ModelTriangle.{0} n) (K : SmallVertex n → ℤ),
        (∀ s t, (C s t).IsSimpleArc
          (ModelTriangle.triangulation.{0}.edgeSet
            (ModelTriangle.triangulation.{0}.side () (a + 2)))
          (ModelTriangle.triangulation.{0}.edgeSet
            (ModelTriangle.triangulation.{0}.side () (a + 2 + 2))) s t) →
        (∀ s t, (C' s t).IsSimpleArc
          (ModelTriangle.triangulation.{0}.edgeSet
            (ModelTriangle.triangulation.{0}.side () (a + 2)))
          (ModelTriangle.triangulation.{0}.edgeSet
            (ModelTriangle.triangulation.{0}.side () a)) s t) →
        (∀ (b : SmallVertex n) (m : Fin 3), b.1 m ≤ v.1 m → v.1 (m + 2) ≤ b.1 (m + 2) →
          K b = v.1 (m + 2) * b.1 (m + 1) + v.1 (m + 1) * b.1 m + b.1 m * v.1 (m + 2)) →
        ∀ i j k : ℕ, i = v.1 a → j = v.1 (a + 2) → k = v.1 (a + 1) → ∀ h : i + j + k = n,
          φ (((w ^ (n * j * k))⁻¹ : Rˣ) •
              (QuantumGroup.qdet (w ^ (2 * n ^ 2))⁻¹ (fun r c : Fin j =>
                  StatedSLnSkein.mk _ R (w ^ n) (C ⟨i + k + r, by omega⟩ ⟨i + k + c, by omega⟩)) *
                QuantumGroup.qdet (w ^ (2 * n ^ 2))⁻¹ fun r c : Fin k =>
                  StatedSLnSkein.mk _ R (w ^ n) (C' ⟨i + r, by omega⟩ ⟨i + j + c, by omega⟩))) =
            faceMonomial w ModelTriangle.triangulation.{0} () K := by
  obtain ⟨φ, hφ⟩ := SLnTriangle.exists_forall_isSLnTriangleMap hn w _ _ _ _ _
    ModelTriangle.isSmooth_triangulation
  exact ⟨φ, (hφ (fun p q h => Prod.ext rfl h) ()).2,
    (hφ (fun p q h => Prod.ext rfl h) ()).2.hasFrameValues⟩

end Skein.TriangleMapSanity

end
