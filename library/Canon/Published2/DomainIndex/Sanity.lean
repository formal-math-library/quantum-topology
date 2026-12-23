/-
Tests for the Maslov index of a domain.
-/
import Canon.FloerAnalysis.Domain
import Canon.Lemmas.Links2.DomainIndex
import Canon.Published2.DomainIndex
import Canon.Published2.Grid.Domain
import Canon.Topology.ThreeManifold.HeegaardFloer.EmptyPolygon.Sanity
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Ring

/-!
# Tests for `Published2.DomainIndex`

* The whole surface of genus `g` has Euler measure `2 - 2 g`, and as a domain from a generator to
  itself it has index `2 k`, with `k` the number of basepoints.
* The index is additive in the domain, and the constant disc has index zero.
* A region that is a disc with `2 n` corners has Euler measure `1 - n / 2`.
* On the sphere with two circles that meet in two points and with two basepoints, the positive ones
  of the domains of index one from `q` to `p` are the two bigons without basepoint, and there is no
  domain of index one from `p` to `q`.
* The square of the grid diagram of the unknot is a domain of index one.
* On grid diagrams the point measure is that of `Published2.GridDomain`.
* For curves on a surface the Euler measure and the point measure are those of `FloerAnalysis`.
-/

namespace Published2.DomainIndex.DomainIndexSanity

open PointedHeegaardDiagram PointedHeegaardDiagram.Examples

variable {D : PointedHeegaardDiagram}

/-! ### The whole surface -/

/-- The regions have four corners for every point. -/
theorem sum_card_corner (D : PointedHeegaardDiagram) :
    ∑ R, Nat.card {c : D.Point × Bool × Bool // D.corner c.1 c.2.1 c.2.2 = R} =
      4 * Nat.card D.Point := by
  rw [← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv _), Nat.card_prod, Nat.card_prod,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm]

/-- Arcs with ends are counted by the points at which they start. -/
theorem card_isSome {A P : Type*} (e : A → Option (P × P)) (h : ∀ p, ∃! a, ∃ q, e a = some (p, q)) :
    Nat.card {a // (e a).isSome} = Nat.card P := by
  refine Nat.card_eq_of_bijective (fun a => ((e a.1).get a.2).1) ⟨fun a b hab => ?_, fun p => ?_⟩
  · have key : ∀ a : {a // (e a).isSome}, ∃ q, e a.1 = some (((e a.1).get a.2).1, q) := fun a =>
      ⟨((e a.1).get a.2).2, (Option.some_get a.2).symm⟩
    have hab' : ((e a.1).get a.2).1 = ((e b.1).get b.2).1 := hab
    exact Subtype.ext ((h _).unique (key a) (hab' ▸ key b))
  · obtain ⟨a, ⟨q, hq⟩, -⟩ := h p
    refine ⟨⟨a, by rw [hq]; rfl⟩, ?_⟩
    simp only [hq, Option.get_some]

/-- Property. The whole surface has Euler measure `2 - 2 g`. -/
theorem eulerMeasure_one (D : PointedHeegaardDiagram) :
    eulerMeasure D (fun _ => 1) = 2 - 2 * D.g := by
  have h1 : (∑ R, (Nat.card {c : D.Point × Bool × Bool // D.corner c.1 c.2.1 c.2.2 = R} : ℚ)) =
      4 * Nat.card D.Point := by exact_mod_cast sum_card_corner D
  have h2 : (2 - 2 * (D.g : ℚ)) = (∑ R, (2 - (Nat.card (D.boundaryCycles R) : ℚ))) -
      (Nat.card D.Point + Nat.card D.Point) + Nat.card D.Point := by
    have h := D.euler_eq
    rw [card_isSome _ D.alpha_tail, card_isSome _ D.beta_tail] at h
    have h' := congrArg (Int.cast : ℤ → ℚ) h
    push_cast at h'
    exact h'
  simp only [eulerMeasure, Int.cast_one, one_mul]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, h1, h2]
  ring

/-- Property. As a domain from a generator to itself the whole surface has index `2 k`. -/
theorem maslovIndex_one (x : D.Generator) : maslovIndex x x (fun _ => 1) = 2 * D.k := by
  have h : pointMeasure x (fun _ => 1) = D.g + D.k - 1 := by
    have h4 : ∀ p ∈ x.points, (∑ _s : Bool, ∑ _t : Bool, ((1 : ℤ) : ℚ)) / 4 = 1 := fun p _ => by
      norm_num
    rw [pointMeasure, Finset.sum_congr rfl h4, Finset.sum_const, x.card_points, nsmul_eq_mul,
      mul_one, Nat.cast_sub (le_add_left D.one_le_k), Nat.cast_add, Nat.cast_one]
  rw [maslovIndex, eulerMeasure_one, h]
  ring

/-! ### Additivity -/

/-- Property. The index is additive in the domain. -/
theorem maslovIndex_add (x y : D.Generator) (φ ψ : D.Region → ℤ) :
    maslovIndex x y (φ + ψ) = maslovIndex x y φ + maslovIndex x y ψ := by
  simp only [maslovIndex, eulerMeasure, pointMeasure, Pi.add_apply, Int.cast_add, add_mul,
    Finset.sum_add_distrib, add_div]
  ring

/-- Property. The constant disc has index zero, so it is no domain of index one. -/
theorem zero_notMem [DecidableEq D.Point] (x : D.Generator) : (0 : D.Region → ℤ) ∉
    indexOneDomains x x := fun h => by
  have := h.2
  have h0 := maslovIndex_add x x 0 0
  rw [add_zero, this] at h0
  norm_num at h0

/-! ### Polygons -/

/-- Property. A region with one boundary cycle and `2 n` corners has Euler measure `1 - n / 2`. -/
theorem eulerMeasure_polygon [DecidableEq D.Region] (R : D.Region) (n : ℕ)
    (h : Nat.card (D.boundaryCycles R) = 1)
    (h' : Nat.card {c : D.Point × Bool × Bool // D.corner c.1 c.2.1 c.2.2 = R} = 2 * n) :
    eulerMeasure D (Pi.single R 1) = 1 - n / 2 := by
  rw [eulerMeasure, Finset.sum_eq_single R (fun R' _ hR => by rw [Pi.single_eq_of_ne hR]; simp)
    fun h => absurd (Finset.mem_univ R) h, Pi.single_eq_same, h, h']
  push_cast
  ring

/-- Value. On the sphere the Euler measure is half the sum of the four coefficients. -/
theorem eulerMeasure_sphere (φ : Bool × Bool → ℤ) : eulerMeasure genusZeroTwoPoints φ =
    (φ (true, true) + φ (true, false) + φ (false, true) + φ (false, false)) / 2 := by
  rw [eulerMeasure, sum_measure_sphere]
  ring

/-- Value. On the sphere the point measure at a generator is a quarter of the sum of the four
coefficients. -/
theorem pointMeasure_sphere (a : Pt) (φ : Bool × Bool → ℤ) :
    pointMeasure (D := genusZeroTwoPoints) (sphereGenerator a) φ =
      (φ (true, true) + φ (true, false) + φ (false, true) + φ (false, false)) / 4 := by
  refine (Finset.sum_singleton _ a).trans ?_
  rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  exact congrArg (· / 4) (add_assoc _ _ _).symm

/-- Value. On the sphere the index of a domain is the sum of its four coefficients. -/
theorem maslovIndex_sphere (a b : Pt) (φ : Bool × Bool → ℤ) :
    maslovIndex (D := genusZeroTwoPoints) (sphereGenerator a) (sphereGenerator b) φ =
      φ (true, true) + φ (true, false) + φ (false, true) + φ (false, false) := by
  rw [maslovIndex, eulerMeasure_sphere, pointMeasure_sphere, pointMeasure_sphere]
  ring

/-- Value. On the sphere a bigon without basepoint is a domain of index one from `q` to `p`.  So is
twice this bigon less the other one, although it is not positive.  A bigon with a basepoint, which
runs from `p` to `q`, is not. -/
theorem mem_indexOneDomains_sphere :
    (fun R : Bool × Bool => if R = (false, true) then (1 : ℤ) else 0) ∈
        indexOneDomains (D := genusZeroTwoPoints) (sphereGenerator .q) (sphereGenerator .p) ∧
      (fun R : Bool × Bool => if R = (false, true) then (2 : ℤ) else
          if R = (true, false) then -1 else 0) ∈
        indexOneDomains (D := genusZeroTwoPoints) (sphereGenerator .q) (sphereGenerator .p) ∧
      (fun R : Bool × Bool => if R = (true, true) then (1 : ℤ) else 0) ∉
        indexOneDomains (D := genusZeroTwoPoints) (sphereGenerator .p) (sphereGenerator .q) := by
  refine ⟨⟨(mem_domainsZero_sphere _ _ (by decide) _).2 (by decide), ?_⟩,
    ⟨(mem_domainsZero_sphere _ _ (by decide) _).2 (by decide), ?_⟩, fun h => absurd
      ((mem_domainsZero_sphere _ _ (by decide) _).1 h.1) (by decide)⟩ <;>
    rw [maslovIndex_sphere] <;> decide +kernel

/-- Value. On the sphere two of the domains of index one from `q` to `p` are positive, and there is
no domain of index one from `p` to `q`: the differential of `q` is `p + p = 0`, and that of `p` is
`0`. -/
theorem ncard_indexOneDomains_sphere :
    {φ ∈ indexOneDomains (D := genusZeroTwoPoints) (sphereGenerator .q) (sphereGenerator .p) |
        genusZeroTwoPoints.IsPositive φ}.ncard = 2 ∧
      indexOneDomains (D := genusZeroTwoPoints) (sphereGenerator .p) (sphereGenerator .q) = ∅ := by
  constructor
  · refine Set.ncard_eq_two.2 ⟨fun R => if R = (false, true) then 1 else 0,
      fun R => if R = (true, false) then 1 else 0, fun h => ?_, Set.ext fun φ => ?_⟩
    · exact absurd (congrFun h (true, false)) (by decide)
    · constructor
      · rintro ⟨⟨h, -⟩, hpos⟩
        obtain ⟨h1, h2, h3⟩ := (mem_domainsZero_sphere _ _ (by decide) _).1 h
        rw [if_pos rfl] at h3
        have h4 := hpos (true, false)
        have h5 := hpos (false, true)
        have h6 : φ (true, false) = 0 ∧ φ (false, true) = 1 ∨
            φ (true, false) = 1 ∧ φ (false, true) = 0 := by omega
        refine h6.imp (fun h => funext ?_) fun h => funext ?_ <;> rintro ⟨_ | _, _ | _⟩ <;>
          simp [h1, h2, h.1, h.2]
      · rintro (rfl | rfl)
        · exact ⟨mem_indexOneDomains_sphere.1, by unfold IsPositive; decide⟩
        · refine ⟨⟨(mem_domainsZero_sphere _ _ (by decide) _).2 (by decide), ?_⟩,
            by unfold IsPositive; decide⟩
          rw [maslovIndex_sphere]
          decide +kernel
  · refine Set.eq_empty_of_forall_notMem fun φ ⟨h, hφ⟩ => ?_
    obtain ⟨h1, h2, h3⟩ := (mem_domainsZero_sphere _ _ (by decide) _).1 h
    rw [if_neg (by decide)] at h3
    rw [maslovIndex_sphere, h1, h2] at hφ
    have h4 : φ (true, false) + φ (false, true) = 1 := by
      have : ((φ (true, false) + φ (false, true) : ℤ) : ℚ) = 1 := by
        push_cast
        push_cast at hφ
        linarith
      exact_mod_cast this
    omega

/-- The generator of the grid diagram of the unknot at the crossings `c 0 i` and `c 1 (i + 1)`. -/
def gridGenerator (i : Fin 2) : torusGrid.Generator where
  points := {⟨0, i⟩, ⟨1, i + 1⟩}
  card_points := by revert i; decide
  alpha_mem := by revert i; decide
  beta_mem := by revert i; decide

/-- Value. The square `R 0 1` of the grid diagram of the unknot, which is an empty embedded square
in the sense of the library, is a domain of index one. -/
theorem square_mem_indexOneDomains :
    ⇑EmptyPolygonChecks.chainSq ∈ indexOneDomains (gridGenerator 1) (gridGenerator 0) := by
  have hp : ∀ i, pointMeasure (gridGenerator i) EmptyPolygonChecks.chainSq = 1 / 2 := by
    decide +kernel
  have he : eulerMeasure torusGrid EmptyPolygonChecks.chainSq = 0 := by
    have h := eulerMeasure_polygon (D := torusGrid) (⟨0, 1⟩ : Cell) 2
      ((EmptyPolygonChecks.natCard_boundaryCycles_grid _).trans (by decide +kernel))
      (Nat.card_eq_fintype_card.trans (by decide +kernel))
    have h' : ⇑EmptyPolygonChecks.chainSq = Pi.single (⟨0, 1⟩ : Cell) 1 := by
      decide +kernel
    rw [h', h]
    norm_num
  refine ⟨⟨?_, by decide +kernel⟩, ?_⟩
  · unfold domains
    decide +kernel
  · rw [maslovIndex, he, hp, hp]
    norm_num

/-! ### Grid diagrams -/

/-- On a diagram whose crossings and regions are those of a toroidal grid, such that the square
`r R` of a region has the crossing `c p` as its lower left corner when `R` lies to the upper right
of `p`, the point measure is `Published2.GridDomain.pointMeasure`. -/
theorem pointMeasure_grid {n : ℕ} [NeZero n] (c : D.Point ≃ Fin n × Fin n)
    (r : D.Region → Fin n × Fin n) (hr : ∀ p, r (D.corner p true false) = c p ∧
      r (D.corner p true true) = ((c p).1 - 1, (c p).2) ∧
      r (D.corner p false true) = ((c p).1 - 1, (c p).2 - 1) ∧
      r (D.corner p false false) = ((c p).1, (c p).2 - 1))
    (x : D.Generator) (y : Grid.State n) (hx : ∀ p, p ∈ x.points ↔ y (c p).1 = (c p).2)
    (φ : Fin n × Fin n → ℤ) : pointMeasure x (φ ∘ r) = GridDomain.pointMeasure φ y := by
  have h : ∀ p ∈ x.points, ((c p).1, y (c p).1) = c p := fun p hp => Prod.ext rfl ((hx p).1 hp)
  refine Finset.sum_nbij' (fun p => (c p).1) (fun i => c.symm (i, y i))
    (fun _ _ => Finset.mem_univ _) (fun i _ => (hx _).2 (by rw [c.apply_symm_apply]))
    (fun p hp => by rw [h p hp, c.symm_apply_apply]) (fun i _ => by rw [c.apply_symm_apply])
    fun p hp => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hr p
  simp only [Fintype.sum_bool, Function.comp_apply, h1, h2, h3, h4, GridDomain.localMultiplicity,
    (hx p).1 hp]
  ring

/-- The grid diagram of the unknot is such a diagram. -/
theorem pointMeasure_torusGrid (i : Fin 2) (φ : Fin 2 × Fin 2 → ℤ) :
    pointMeasure (gridGenerator i) (fun R => φ (R.j, R.i)) =
      GridDomain.pointMeasure φ (Equiv.addLeft i) :=
  pointMeasure_grid (D := torusGrid)
    ⟨fun p => (p.j, p.i), fun q => ⟨q.2, q.1⟩, fun _ => rfl, fun _ => rfl⟩
    (fun R => (R.j, R.i)) (by decide) _ _ (by revert i; decide) φ

/-! ### Curves on a surface -/

section Curves

open FloerAnalysis (IsCrossing quadrantPoint crossingChart)

variable {S : Type*} [TopologicalSpace S] {d : ℕ} {a b : Fin d → Set S} {r : D.Region → Set S}
  {φ : D.Region → ℤ} {f : S → ℤ}

/-- Let the regions `R` of the diagram correspond to the regions `r R` of two families of curves on
a surface, with equal numbers of corners and with Euler characteristic two less the number of
boundary cycles. Then the Euler measure is that of the curves. -/
theorem eulerMeasure_curves (hr : Set.BijOn r Set.univ (FloerAnalysis.regions a b))
    (hχ : ∀ R, AlgebraicTopology.eulerCharacteristic (r R) = 2 - Nat.card (D.boundaryCycles R))
    (hc : ∀ R, FloerAnalysis.cornerCount a b (r R) =
      Nat.card {c : D.Point × Bool × Bool // D.corner c.1 c.2.1 c.2.2 = R})
    (hf : ∀ R, ∀ p ∈ r R, f p = φ R) : FloerAnalysis.eulerMeasure a b f = eulerMeasure D φ := by
  have key : ∀ R, FloerAnalysis.regionValue f (r R) = φ R := fun R => by
    obtain ⟨p, hp, h⟩ := hr.mapsTo (Set.mem_univ R)
    have hne : (r R).Nonempty := ⟨p, h ▸ mem_connectedComponentIn hp⟩
    rw [FloerAnalysis.regionValue, dif_pos hne]
    exact hf R _ hne.some_mem
  rw [FloerAnalysis.eulerMeasure, ← finsum_mem_eq_of_bijOn r hr fun R _ => rfl, finsum_mem_univ,
    finsum_eq_sum_of_fintype, eulerMeasure]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [key, hχ, hc]
  push_cast
  rfl

/-- Let moreover the points `p` of the diagram correspond to crossings `P p` of the curves, and the
corners at `p` to the quarters at `P p`. Then the point measure is that of the curves. -/
theorem pointMeasure_curves {P : D.Point → S} (hP : ∀ p, IsCrossing a b (P p))
    (hq : ∀ p, ∃ e : ZMod 4 ≃ Bool × Bool, ∀ j,
      quadrantPoint (crossingChart (hP p)) j ∈ r (D.corner p (e j).1 (e j).2))
    (hf : ∀ R, ∀ p ∈ r R, f p = φ R) {x : D.Generator} {x' : SymmetricProductSpace S d}
    (hx : SymmetricProductSpace.points x' = x.points.val.map P) :
    FloerAnalysis.pointMeasure a b f x' = pointMeasure x φ := by
  rw [FloerAnalysis.pointMeasure, hx, Multiset.map_map, pointMeasure]
  refine Finset.sum_congr rfl fun p _ => ?_
  obtain ⟨e, he⟩ := hq p
  rw [Function.comp_apply, FloerAnalysis.pointMeasureAt, dif_pos (hP p), ← Fintype.sum_prod_type',
    ← e.sum_comp]
  exact congrArg (· / 4) (Finset.sum_congr rfl fun j _ => congrArg _ (hf _ _ (he j)))

end Curves

end Published2.DomainIndex.DomainIndexSanity
