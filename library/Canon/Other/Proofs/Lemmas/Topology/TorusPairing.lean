import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Chains
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.UnitInterval

/-!
# Detecting tori by two nowhere zero functions

Two nowhere zero functions `a, b` on a space give two integral one-cocycles, the increments of
their logarithms. Their cup product vanishes on boundaries, so it detects homology classes of
degree two, in particular those of singular tori.
-/

noncomputable section

open scoped unitInterval

namespace Canon

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- A chosen logarithm of a nowhere zero function on a singular simplex. -/
def simplexLog (a : C(X, {z : ℂ // z ≠ 0})) (τ : SingularSimplex X n) :
    C(stdSimplex ℝ (Fin (n + 1)), ℂ) :=
  (Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts (a.comp τ) (simplexVertex 0)
    (Complex.log (a (τ (simplexVertex 0))))
    (Subtype.ext (Complex.exp_log (a (τ (simplexVertex 0))).2))).exists.choose

theorem exp_simplexLog (a : C(X, {z : ℂ // z ≠ 0})) (τ : SingularSimplex X n)
    (p : stdSimplex ℝ (Fin (n + 1))) : Complex.exp (simplexLog a τ p) = a (τ p) :=
  congrArg Subtype.val (congr_fun (Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (a.comp τ) (simplexVertex 0) (Complex.log (a (τ (simplexVertex 0))))
    (Subtype.ext (Complex.exp_log (a (τ (simplexVertex 0))).2))).exists.choose_spec.2 p)

/-- The increase of a logarithm of `a` between two vertices of a singular simplex. -/
def logIncrement (a : C(X, {z : ℂ // z ≠ 0})) (τ : SingularSimplex X n) (i j : Fin (n + 1)) : ℂ :=
  simplexLog a τ (simplexVertex j) - simplexLog a τ (simplexVertex i)

theorem logIncrement_eq (a : C(X, {z : ℂ // z ≠ 0})) (τ : SingularSimplex X n)
    (L : C(stdSimplex ℝ (Fin (n + 1)), ℂ)) (hL : ∀ p, Complex.exp (L p) = a (τ p))
    (i j : Fin (n + 1)) :
    logIncrement a τ i j = L (simplexVertex j) - L (simplexVertex i) := by
  let c := simplexLog a τ (simplexVertex i) - L (simplexVertex i)
  have hc : Complex.exp c = 1 := by
    rw [Complex.exp_sub, exp_simplexLog, hL, div_self (a _).2]
  have key := Complex.isCoveringMap_exp.eq_of_comp_eq (simplexLog a τ).continuous
    (L.continuous.add continuous_const : Continuous fun p => L p + c)
    (funext fun p => Subtype.ext (by
      show Complex.exp (simplexLog a τ p) = Complex.exp (L p + c)
      rw [Complex.exp_add, hc, mul_one, exp_simplexLog, hL]))
    (simplexVertex i) (by simp [c])
  rw [logIncrement, congr_fun key (simplexVertex j)]
  simp only [Pi.add_apply, c]
  ring

theorem logIncrement_face (a : C(X, {z : ℂ // z ≠ 0})) (τ : SingularSimplex X (n + 1))
    (k : Fin (n + 2)) (i j : Fin (n + 1)) :
    logIncrement a (τ.face k) i j = logIncrement a τ (k.succAbove i) (k.succAbove j) := by
  rw [logIncrement_eq a (τ.face k)
    ((simplexLog a τ).comp ⟨stdSimplex.map k.succAbove, stdSimplex.continuous_map _⟩)
    fun p => exp_simplexLog a τ _]
  simp [logIncrement, simplexVertex, stdSimplex.map_vertex]

/-- The cup product of the cocycles of two nowhere zero functions, as a map on two-chains. -/
def cupPairing (a b : C(X, {z : ℂ // z ≠ 0})) : singularChains X 2 →+ ℂ :=
  evalChain fun τ => logIncrement a τ 0 1 * logIncrement b τ 1 2

theorem cupPairing_boundary (a b : C(X, {z : ℂ // z ≠ 0})) (w : singularChains X 3) :
    cupPairing a b (singularBoundary X 2 w) = 0 :=
  DFunLike.congr_fun
    (singularChains_addHom_ext (f := (cupPairing a b).comp (singularBoundary X 2)) (g := 0)
      fun τ => by
      simp [cupPairing, singularBoundary_toChain, Fin.sum_univ_four, logIncrement_face,
        Fin.succAbove, Fin.lt_def]
      simp only [logIncrement]
      ring) w

/-- Cycles of equal class have equal pairings. -/
theorem cupPairing_eq_of_cycleClass_eq {z w : singularCycles X 1}
    (h : cycleClass X 1 z = cycleClass X 1 w) (a b : C(X, {z : ℂ // z ≠ 0})) :
    cupPairing a b z.1 = cupPairing a b w.1 := by
  obtain ⟨v, hv⟩ := (cycleClass_eq_zero_iff (z - w)).1 (by rw [map_sub, h, sub_self])
  have := cupPairing_boundary a b v
  rw [hv, AddSubgroup.coe_sub, map_sub, sub_eq_zero] at this
  exact this

/-! ### Tori -/

/-- The lower triangle of the unit square. -/
def lowerTriangle : C(stdSimplex ℝ (Fin 3), I × I) :=
  ⟨fun p => (⟨p 1 + p 2, add_nonneg (stdSimplex.zero_le p 1) (stdSimplex.zero_le p 2), by
      have h := stdSimplex.sum_eq_one p
      simp only [Fin.sum_univ_three] at h
      linarith [stdSimplex.zero_le p 0]⟩, ⟨p 2, stdSimplex.zero_le p 2, stdSimplex.le_one p 2⟩),
    Continuous.prodMk
      (Continuous.subtype_mk (((continuous_apply (1 : Fin 3)).comp continuous_subtype_val).add
        ((continuous_apply (2 : Fin 3)).comp continuous_subtype_val)) _)
      (Continuous.subtype_mk ((continuous_apply (2 : Fin 3)).comp continuous_subtype_val) _)⟩

/-- The upper triangle of the unit square. -/
def upperTriangle : C(stdSimplex ℝ (Fin 3), I × I) :=
  ContinuousMap.prodSwap.comp lowerTriangle

/-- A map of the unit square that takes equal values at opposite points of the sides. -/
def IsTorus (T : C(I × I, X)) : Prop :=
  ∀ t, T (0, t) = T (1, t) ∧ T (t, 0) = T (t, 1)

/-- The chain of a map of the square: the lower triangle minus the upper one. -/
def squareChain (T : C(I × I, X)) : singularChains X 2 :=
  SingularSimplex.toChain (T.comp lowerTriangle) - SingularSimplex.toChain (T.comp upperTriangle)

theorem pushChain_squareChain (f : C(X, Y)) (T : C(I × I, X)) :
    pushChain f 2 (squareChain T) = squareChain (f.comp T) := by
  simp [squareChain, ContinuousMap.comp_assoc]

theorem squareChain_mem {T : C(I × I, X)} (h : IsTorus T) :
    squareChain T ∈ singularCycles X 1 := by
  have right' : ∀ p : stdSimplex ℝ (Fin 2), lowerTriangle (stdSimplex.map Fin.succ p)
      = (1, ⟨p 1, stdSimplex.zero_le p 1, stdSimplex.le_one p 1⟩) := fun p => by
    have := stdSimplex.sum_eq_one p
    simp only [Fin.sum_univ_two] at this
    apply Prod.ext <;> apply Subtype.ext <;>
      simp [lowerTriangle, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
        Finset.sum_filter, Fin.sum_univ_two, this]
  have bottom : ∀ p : stdSimplex ℝ (Fin 2), lowerTriangle (stdSimplex.map (Fin.succAbove 2) p)
      = (⟨p 1, stdSimplex.zero_le p 1, stdSimplex.le_one p 1⟩, 0) := fun p => by
    apply Prod.ext <;> apply Subtype.ext <;>
      simp [lowerTriangle, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
        Finset.sum_filter, Fin.sum_univ_two, Fin.succAbove, Fin.lt_def]
  have diag : ∀ p : stdSimplex ℝ (Fin 2), lowerTriangle (stdSimplex.map (Fin.succAbove 1) p)
      = (⟨p 1, stdSimplex.zero_le p 1, stdSimplex.le_one p 1⟩,
        ⟨p 1, stdSimplex.zero_le p 1, stdSimplex.le_one p 1⟩) := fun p => by
    apply Prod.ext <;> apply Subtype.ext <;>
      simp [lowerTriangle, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
        Finset.sum_filter, Fin.sum_univ_two, Fin.succAbove, Fin.lt_def]
  have e0 : SingularSimplex.face (T.comp lowerTriangle) 0 =
      SingularSimplex.face (T.comp upperTriangle) 2 := by
    ext p
    simp [SingularSimplex.face, upperTriangle, right', bottom, (h _).1]
  have e1 : SingularSimplex.face (T.comp lowerTriangle) 1 =
      SingularSimplex.face (T.comp upperTriangle) 1 := by
    ext p
    simp [SingularSimplex.face, upperTriangle, diag]
  have e2 : SingularSimplex.face (T.comp lowerTriangle) 2 =
      SingularSimplex.face (T.comp upperTriangle) 0 := by
    ext p
    simp [SingularSimplex.face, upperTriangle, right', bottom, (h _).2]
  show singularBoundary X 1 _ = 0
  rw [squareChain, map_sub, singularBoundary_toChain, singularBoundary_toChain]
  simp [Fin.sum_univ_three, e0, e1, e2]
  abel

/-- The homology class of a singular torus. -/
def torusClass (T : C(I × I, X)) (h : IsTorus T) : singularHomology 2 X :=
  cycleClass X 1 ⟨squareChain T, squareChain_mem h⟩

theorem IsTorus.comp {T : C(I × I, X)} (h : IsTorus T) (f : C(X, Y)) : IsTorus (f.comp T) :=
  fun t => ⟨congrArg f (h t).1, congrArg f (h t).2⟩

theorem singularHomologyMap_torusClass (f : C(X, Y)) (T : C(I × I, X)) (h : IsTorus T) :
    singularHomologyMap 2 f (torusClass T h) = torusClass (f.comp T) (h.comp f) := by
  rw [torusClass, singularHomologyMap_cycleClass f _
    (pushChain_squareChain f T ▸ squareChain_mem (h.comp f))]
  exact congrArg (cycleClass Y 1) (Subtype.ext (pushChain_squareChain f T))

/-- The pairing of two functions on a torus in terms of their logarithms on the square. -/
theorem cupPairing_squareChain (a b : C(X, {z : ℂ // z ≠ 0})) (T : C(I × I, X))
    (A B : C(I × I, ℂ)) (hA : ∀ p, Complex.exp (A p) = a (T p))
    (hB : ∀ p, Complex.exp (B p) = b (T p)) :
    cupPairing a b (squareChain T) =
      (A (1, 0) - A (0, 0)) * (B (1, 1) - B (1, 0)) -
        (A (0, 1) - A (0, 0)) * (B (1, 1) - B (0, 1)) := by
  have v : ∀ i : Fin 3, lowerTriangle (simplexVertex i) = ![(0, 0), (1, 0), (1, 1)] i := by
    intro i
    fin_cases i <;> apply Prod.ext <;> apply Subtype.ext <;>
      simp [lowerTriangle, simplexVertex]
  rw [squareChain, map_sub, cupPairing, evalChain_toChain, evalChain_toChain,
    logIncrement_eq a (T.comp lowerTriangle) (A.comp lowerTriangle) (fun p => hA _),
    logIncrement_eq b (T.comp lowerTriangle) (B.comp lowerTriangle) (fun p => hB _),
    logIncrement_eq a (T.comp upperTriangle) (A.comp upperTriangle) (fun p => hA _),
    logIncrement_eq b (T.comp upperTriangle) (B.comp upperTriangle) (fun p => hB _)]
  simp [upperTriangle, v]

/-- Two tori on which a pairing differs are not homologous. -/
theorem torusClass_ne_of_cupPairing_ne {T U : C(I × I, X)} (hT : IsTorus T) (hU : IsTorus U)
    (a b : C(X, {z : ℂ // z ≠ 0}))
    (h : cupPairing a b (squareChain T) ≠ cupPairing a b (squareChain U)) :
    torusClass T hT ≠ torusClass U hU := fun e =>
  h (cupPairing_eq_of_cycleClass_eq e a b)

/-- A torus on which a pairing does not vanish is not null-homologous. -/
theorem torusClass_ne_zero {T : C(I × I, X)} (hT : IsTorus T) (a b : C(X, {z : ℂ // z ≠ 0}))
    (h : cupPairing a b (squareChain T) ≠ 0) : torusClass T hT ≠ 0 := fun e => by
  refine h ?_
  have := cupPairing_eq_of_cycleClass_eq (z := ⟨squareChain T, squareChain_mem hT⟩) (w := 0)
    (e.trans (map_zero _).symm) a b
  rwa [AddSubgroup.coe_zero, map_zero] at this

end Canon

end
