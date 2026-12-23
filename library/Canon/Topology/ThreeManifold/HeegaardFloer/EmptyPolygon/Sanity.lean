import Canon.Topology.ThreeManifold.HeegaardFloer.EmptyPolygon
import Canon.Lemmas.HeegaardFloer.SmallDiagrams
import Canon.Lemmas.HeegaardFloer.GridFour
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Group.Finsupp

namespace PointedHeegaardDiagram.EmptyPolygonChecks

open Relation

open PointedHeegaardDiagram.Examples

/-- The turn on the darts of a region of `twoPointS1S2` is decidable. -/
instance instDecidableRelBoundaryTurn (R : twoPointS1S2.Region) :
    DecidableRel (twoPointS1S2.boundaryTurn R) :=
  fun d d' => by unfold boundaryTurn; infer_instance

/-- The 2-chain of the bigon `B`, with its support written out. -/
def chainB : twoPointS1S2.Region →₀ ℤ :=
  ⟨{ABRegion.B}, fun r => if r = ABRegion.B then 1 else 0, by decide⟩

/-- The 2-chain of the bigon `B'`. -/
def chainB' : twoPointS1S2.Region →₀ ℤ :=
  ⟨{ABRegion.B'}, fun r => if r = ABRegion.B' then 1 else 0, by decide⟩

/-- The 2-chain of the annulus `A`. -/
def chainA : twoPointS1S2.Region →₀ ℤ :=
  ⟨{ABRegion.A}, fun r => if r = ABRegion.A then 1 else 0, by decide⟩

/-- The 2-chain `B + B'`. -/
def chainBB' : twoPointS1S2.Region →₀ ℤ :=
  ⟨{ABRegion.B, ABRegion.B'}, fun r => if r = ABRegion.A then 0 else 1, by decide⟩

/-- The 2-chain `A + B + B'`, the whole surface. -/
def chainAll : twoPointS1S2.Region →₀ ℤ :=
  ⟨Finset.univ, fun _ => 1, by decide⟩

/-- The chains are formal sums of regions: `B` is the single region `B` with coefficient 1. -/
theorem chainB_eq_single : chainB = Finsupp.single ABRegion.B 1 := by
  ext r
  cases r <;> simp [chainB]

/-- `B + B'` is the formal sum of the chains of `B` and of `B'`. -/
theorem chainBB'_eq_add : chainBB' = chainB + chainB' := by
  ext r
  cases r <;> decide

/-- `{p}` is a generator: one point, on the α and on the β circle. -/
theorem isGenerator_p : twoPointS1S2.IsGenerator ({Pt.p} : Finset Pt) := by
  unfold IsGenerator
  decide +kernel

/-- `{q}` is a generator. -/
theorem isGenerator_q : twoPointS1S2.IsGenerator ({Pt.q} : Finset Pt) := by
  unfold IsGenerator
  decide +kernel

/-- `{p, q}` is not a generator: two points where `g + k − 1 = 1` is asked. -/
theorem not_isGenerator_pq : ¬ twoPointS1S2.IsGenerator ({Pt.p, Pt.q} : Finset Pt) := by
  unfold IsGenerator
  decide +kernel

/-- The empty set is not a generator: it meets no circle. -/
theorem not_isGenerator_empty : ¬ twoPointS1S2.IsGenerator (∅ : Finset Pt) := by
  unfold IsGenerator
  decide +kernel

/-- The value of `∂(∂(B)|_α)` at `p` is `−1` and at `q` is `+1`: `∂(∂(B)|_α) = q − p`. -/
theorem alphaBoundaryChain_B : twoPointS1S2.alphaBoundaryChain chainB Pt.p = -1 ∧
    twoPointS1S2.alphaBoundaryChain chainB Pt.q = 1 := by
  decide +kernel

/-- The sign: `B` lies in `π_2(p, q)` and not in `π_2(q, p)`. -/
theorem chainB_mem_piTwo : chainB ∈ twoPointS1S2.piTwo {Pt.p} {Pt.q} ∧
    chainB ∉ twoPointS1S2.piTwo {Pt.q} {Pt.p} := by
  simp only [piTwo, Set.mem_ofPred_eq]
  decide +kernel

/-- Both bigons run from `p` to `q`: `B'` lies in `π_2(p, q)` as well. -/
theorem chainB'_mem_piTwo : chainB' ∈ twoPointS1S2.piTwo {Pt.p} {Pt.q} := by
  simp only [piTwo, Set.mem_ofPred_eq]
  decide +kernel

/-- The whole surface lies in `π_2(p, p)` but not in `π^0_2(p, p)`: it covers the basepoint. -/
theorem chainAll_mem_piTwo_not_piTwoZero : chainAll ∈ twoPointS1S2.piTwo {Pt.p} {Pt.p} ∧
    chainAll ∉ twoPointS1S2.piTwoZero {Pt.p} {Pt.p} := by
  simp only [piTwoZero, piTwo, Set.mem_ofPred_eq]
  decide +kernel

/-- Pigeonhole: each α circle holds exactly one point of a generator (`g + k − 1` points, each
of the `g + k − 1` circles hit). -/
theorem existsUnique_alpha_of_isGenerator (D : PointedHeegaardDiagram) {x : Finset D.Point}
    (hx : D.IsGenerator x) (i : Fin (D.g + D.k - 1)) : ∃! p, p ∈ x ∧ D.alphaOf p = i := by
  obtain ⟨hcard, hα, -⟩ := hx
  let f : x → Fin (D.g + D.k - 1) := fun p => D.alphaOf p.1
  have hsurj : Function.Surjective f := fun j => by
    obtain ⟨p, hp, hpj⟩ := hα j
    exact ⟨⟨p, hp⟩, hpj⟩
  have hcard' : Fintype.card x = Fintype.card (Fin (D.g + D.k - 1)) := by
    simp [hcard]
  have hinj : Function.Injective f :=
    ((Fintype.bijective_iff_surjective_and_card f).2 ⟨hsurj, hcard'⟩).1
  obtain ⟨⟨p, hp⟩, hpi⟩ := hsurj i
  refine ⟨p, ⟨hp, hpi⟩, fun q hq => ?_⟩
  have h : f ⟨q, hq.1⟩ = f ⟨p, hp⟩ := by
    show D.alphaOf q = D.alphaOf p
    rw [hq.2]
    exact hpi.symm
  exact congrArg Subtype.val (hinj h)

/-- Pigeonhole: each β circle holds exactly one point of a generator. -/
theorem existsUnique_beta_of_isGenerator (D : PointedHeegaardDiagram) {x : Finset D.Point}
    (hx : D.IsGenerator x) (j : Fin (D.g + D.k - 1)) : ∃! p, p ∈ x ∧ D.betaOf p = j := by
  obtain ⟨hcard, -, hβ⟩ := hx
  let f : x → Fin (D.g + D.k - 1) := fun p => D.betaOf p.1
  have hsurj : Function.Surjective f := fun l => by
    obtain ⟨p, hp, hpl⟩ := hβ l
    exact ⟨⟨p, hp⟩, hpl⟩
  have hcard' : Fintype.card x = Fintype.card (Fin (D.g + D.k - 1)) := by
    simp [hcard]
  have hinj : Function.Injective f :=
    ((Fintype.bijective_iff_surjective_and_card f).2 ⟨hsurj, hcard'⟩).1
  obtain ⟨⟨p, hp⟩, hpj⟩ := hsurj j
  refine ⟨p, ⟨hp, hpj⟩, fun q hq => ?_⟩
  have h : f ⟨q, hq.1⟩ = f ⟨p, hp⟩ := by
    show D.betaOf q = D.betaOf p
    rw [hq.2]
    exact hpj.symm
  exact congrArg Subtype.val (hinj h)

/-- The point measure of `B` is `1/4` at both crossings; that of `B + B'` is `1/2`. -/
theorem pointMeasure_values : twoPointS1S2.pointMeasure chainB Pt.p = 1 / 4 ∧
    twoPointS1S2.pointMeasure chainB Pt.q = 1 / 4 ∧
    twoPointS1S2.pointMeasure chainBB' Pt.p = 1 / 2 := by
  decide +kernel

/-- The vertices of `B` are `p` and `q`; `B + B'` has none (µ = 1/2 at both crossings). -/
theorem vertices_values : twoPointS1S2.vertices chainB = {Pt.p, Pt.q} ∧
    twoPointS1S2.vertices chainBB' = ∅ := by
  decide +kernel

/-- The boundary cycles of every region, counted by closed growths. -/
theorem natCard_boundaryCycles (R : twoPointS1S2.Region) :
    Nat.card (twoPointS1S2.boundaryCycles R) =
    (Finset.univ.image (fun d => reach (symmClosure (twoPointS1S2.boundaryTurn R)) d 3)).card :=
  natCard_quot _ 3 (by revert R; decide +kernel)

/-- The Euler characteristic of the closure of `B` is `1`, of the closure of `A` is `−2`. -/
theorem supportEuler_values :
    twoPointS1S2.supportEuler chainB = 1 ∧ twoPointS1S2.supportEuler chainA = -2 := by
  simp only [supportEuler, natCard_boundaryCycles, Nat.card_eq_fintype_card]
  decide +kernel

/-- The bigon `B` is topologically an embedded disc. -/
theorem isEmbeddedDisc_B : twoPointS1S2.IsEmbeddedDisc chainB := by
  refine ⟨by decide +kernel, ?_, supportEuler_values.1⟩
  intro r r' h h'
  have hr : r = ABRegion.B := by revert r; decide +kernel
  have hr' : r' = ABRegion.B := by revert r'; decide +kernel
  rw [hr, hr']
  exact .refl _

/-- The annulus `A` is not a disc: its closure has Euler characteristic `−2`. -/
theorem not_isEmbeddedDisc_A : ¬ twoPointS1S2.IsEmbeddedDisc chainA := fun h => by
  have := h.2.2
  rw [supportEuler_values.2] at this
  exact absurd this (by decide)

/-- `B + B'` is not a disc: at `p` exactly the two opposite quadrants `B`, `B'` lie in it. -/
theorem not_isEmbeddedDisc_BB' : ¬ twoPointS1S2.IsEmbeddedDisc chainBB' := fun h =>
  h.1 Pt.p (by decide +kernel)

/-- For a chain with coefficients 0 and 1, a crossing lies in the interior of the closure of the
support exactly when its point measure is 1. -/
theorem isInteriorPoint_iff_pointMeasure_eq_one (D : PointedHeegaardDiagram)
    (φ : D.Region →₀ ℤ) (h01 : ∀ R, φ R = 0 ∨ φ R = 1) (p : D.Point) :
    D.IsInteriorPoint φ p ↔ D.pointMeasure φ p = 1 := by
  unfold IsInteriorPoint pointMeasure
  simp only [Fintype.sum_bool]
  rcases h01 (D.corner p true true) with h1 | h1 <;>
  rcases h01 (D.corner p true false) with h2 | h2 <;>
  rcases h01 (D.corner p false true) with h3 | h3 <;>
  rcases h01 (D.corner p false false) with h4 | h4 <;>
  simp [Bool.forall_bool, h1, h2, h3, h4] <;> norm_num

/-- `B` is an empty embedded bigon from `p` to `q`. -/
theorem isEmptyEmbeddedBigon_B : twoPointS1S2.IsEmptyEmbeddedBigon {Pt.p} {Pt.q} chainB :=
  ⟨isGenerator_p, isGenerator_q, ⟨chainB_mem_piTwo.1, by decide +kernel⟩, by decide +kernel,
    isEmbeddedDisc_B, by rw [vertices_values.1]; decide +kernel,
    by rw [vertices_values.1]; decide +kernel, by unfold IsInteriorPoint; decide +kernel⟩

/-- Mathlib's own formal sum `single B 1` is the same empty embedded bigon from `p` to `q`. -/
theorem isEmptyEmbeddedBigon_single :
    twoPointS1S2.IsEmptyEmbeddedBigon {Pt.p} {Pt.q} (Finsupp.single ABRegion.B 1) :=
  chainB_eq_single ▸ isEmptyEmbeddedBigon_B

/-- `B` is not a bigon from `q` to `p`: the sign of `∂(∂(φ)|_α) = y − x` bites. -/
theorem not_isEmptyEmbeddedGon_B_reversed :
    ¬ twoPointS1S2.IsEmptyEmbeddedGon 1 {Pt.q} {Pt.p} chainB :=
  fun h => chainB_mem_piTwo.2 h.2.2.1.1

/-- `B` is not an empty embedded square: it has two vertices, not four. -/
theorem not_isEmptyEmbeddedSquare_B : ¬ twoPointS1S2.IsEmptyEmbeddedSquare {Pt.p} {Pt.q} chainB :=
  fun h => by
    have := h.2.2.2.2.2.1
    rw [vertices_values.1] at this
    exact absurd this (by decide)

/-- The annulus `A` is no empty embedded 2n-gon for any `n`: it holds the basepoint. -/
theorem not_isEmptyEmbeddedGon_A (n : ℕ) (x y : Finset Pt) :
    ¬ twoPointS1S2.IsEmptyEmbeddedGon n x y chainA :=
  fun h => absurd (h.2.2.1.2 0) (by decide)

/-- The turn on the darts of a region of `torusGrid` is decidable. -/
instance instDecidableRelGridTurn (R : torusGrid.Region) :
    DecidableRel (torusGrid.boundaryTurn R) :=
  fun d d' => by unfold boundaryTurn; infer_instance

/-- The 2-chain of the region `R_{01}`. -/
def chainSq : torusGrid.Region →₀ ℤ :=
  ⟨{⟨0, 1⟩}, fun r => if r = (⟨0, 1⟩ : Cell) then 1 else 0, by decide⟩

/-- The generator `{c_{01}, c_{10}}`. -/
def gx : Finset Cell := {⟨0, 1⟩, ⟨1, 0⟩}

/-- The generator `{c_{00}, c_{11}}`. -/
def gy : Finset Cell := {⟨0, 0⟩, ⟨1, 1⟩}

/-- The boundary cycles of every region of `torusGrid`, counted by closed growths. -/
theorem natCard_boundaryCycles_grid (R : torusGrid.Region) : Nat.card (torusGrid.boundaryCycles R) =
    (Finset.univ.image (fun d => reach (symmClosure (torusGrid.boundaryTurn R)) d 4)).card :=
  natCard_quot _ 4 (by revert R; decide +kernel)

/-- `R_{01}` runs from `{c_{01}, c_{10}}` to `{c_{00}, c_{11}}`; its four corners each carry
`µ = 1/4`, so it has four vertices; its closure has Euler characteristic 1. -/
theorem square_values :
    chainSq ∈ torusGrid.piTwoZero gx gy ∧ torusGrid.vertices chainSq = Finset.univ ∧
    torusGrid.supportEuler chainSq = 1 := by
  refine ⟨?_, by decide +kernel, ?_⟩
  · simp only [piTwoZero, piTwo, Set.mem_ofPred_eq]
    decide +kernel
  · simp only [supportEuler, natCard_boundaryCycles_grid, Nat.card_eq_fintype_card]
    decide +kernel

/-- `R_{01}` is an empty embedded square from `{c_{01}, c_{10}}` to `{c_{00}, c_{11}}`. -/
theorem isEmptyEmbeddedSquare_R01 : torusGrid.IsEmptyEmbeddedSquare gx gy chainSq := by
  refine ⟨by unfold IsGenerator; decide +kernel, by unfold IsGenerator; decide +kernel,
    square_values.1, by decide +kernel, ⟨by decide +kernel, ?_, square_values.2.2⟩,
    by rw [square_values.2.1]; decide +kernel, by rw [square_values.2.1]; decide +kernel,
    by unfold IsInteriorPoint; decide +kernel⟩
  intro r r' h h'
  have hr : r = (⟨0, 1⟩ : Cell) := by revert r; decide +kernel
  have hr' : r' = (⟨0, 1⟩ : Cell) := by revert r'; decide +kernel
  rw [hr, hr']
  exact .refl _

/-- `R_{01}` is not a bigon: it has four vertices. -/
theorem not_isEmptyEmbeddedBigon_R01 : ¬ torusGrid.IsEmptyEmbeddedBigon gx gy chainSq := fun h => by
  have := h.2.2.2.2.2.1
  rw [square_values.2.1] at this
  exact absurd this (by decide)

/-- The bigon `B` of the two-point diagram of `S¹ × S²` is an empty embedded 2n-gon for
`n = 1`, and the square `R_{01}` of the grid diagram is one for `n = 2`. -/
theorem isEmptyEmbeddedGon_examples :
    twoPointS1S2.IsEmptyEmbeddedGon 1 {Pt.p} {Pt.q} chainB ∧
      torusGrid.IsEmptyEmbeddedGon 2 gx gy chainSq :=
  ⟨isEmptyEmbeddedBigon_B, isEmptyEmbeddedSquare_R01⟩

/-- The number `n` of an empty embedded 2n-gon is determined by the 2-chain: it is half the
number of its vertices. -/
theorem isEmptyEmbeddedGon_unique (D : PointedHeegaardDiagram) [DecidableEq D.Point] {n m : ℕ}
    {x y x' y' : Finset D.Point} {φ : D.Region →₀ ℤ} (h : D.IsEmptyEmbeddedGon n x y φ)
    (h' : D.IsEmptyEmbeddedGon m x' y' φ) : n = m := by
  have h1 := h.2.2.2.2.2.1
  have h2 := h'.2.2.2.2.2.1
  omega

/-- An empty embedded 2n-gon from `x` to `y` is a positive domain in `π^0_2(x, y)`: its
coefficients are not negative, it vanishes at the basepoints, and `x`, `y` are generators. -/
theorem isEmptyEmbeddedGon_domain (D : PointedHeegaardDiagram) [DecidableEq D.Point] {n : ℕ}
    {x y : Finset D.Point} {φ : D.Region →₀ ℤ} (h : D.IsEmptyEmbeddedGon n x y φ) :
    D.IsGenerator x ∧ D.IsGenerator y ∧ φ ∈ D.piTwoZero x y ∧ ∀ R, 0 ≤ φ R := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun R => ?_⟩
  rcases h.2.2.2.1 R with h0 | h1
  · rw [h0]
  · rw [h1]; exact Int.one_nonneg

/-- The bigon `B` is an empty embedded 2n-gon only for `n = 1`, and only from `p` to `q`. -/
theorem isEmptyEmbeddedGon_B_iff (n : ℕ) :
    twoPointS1S2.IsEmptyEmbeddedGon n {Pt.p} {Pt.q} chainB ↔ n = 1 :=
  ⟨fun h => isEmptyEmbeddedGon_unique _ h isEmptyEmbeddedBigon_B,
    fun h => h ▸ isEmptyEmbeddedBigon_B⟩

/-- The turn on the darts of a region of `genusZeroTwoPoints` is decidable. -/
instance instDecidableRelSphereTurn (R : genusZeroTwoPoints.Region) :
    DecidableRel (genusZeroTwoPoints.boundaryTurn R) :=
  fun d d' => by unfold boundaryTurn; infer_instance

/-- The 2-chain of the two bigons `(true, true)` and `(false, true)` of the sphere with two
basepoints: the half of the sphere on one side of the β circle. -/
def chainHalf : genusZeroTwoPoints.Region →₀ ℤ :=
  ⟨{(true, true), (false, true)}, fun r => if r.2 = true then 1 else 0, by decide⟩

/-- The boundary cycles of every region of `genusZeroTwoPoints`, counted by closed growths. -/
theorem natCard_boundaryCycles_sphere (R : genusZeroTwoPoints.Region) :
    Nat.card (genusZeroTwoPoints.boundaryCycles R) =
      (Finset.univ.image
        (fun d => reach (symmClosure (genusZeroTwoPoints.boundaryTurn R)) d 3)).card :=
  natCard_quot _ 3 (by revert R; decide +kernel)

/-- A disc made of two regions: on the sphere with two basepoints, the two bigons on one side
of the β circle, which meet along an α arc, form an embedded disc.  Its two regions are joined
across that α arc only; at both crossings two neighbouring quadrants lie in it. -/
theorem isEmbeddedDisc_half : genusZeroTwoPoints.IsEmbeddedDisc chainHalf := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · have hjoin : ∀ r r' : Bool × Bool, (r = (true, true) ∧ r' = (false, true)) →
        (fun u v => chainHalf u = 1 ∧ chainHalf v = 1 ∧
          ((∃ a, genusZeroTwoPoints.alphaLeft a = u ∧ genusZeroTwoPoints.alphaRight a = v) ∨
            ∃ b, genusZeroTwoPoints.betaLeft b = u ∧ genusZeroTwoPoints.betaRight b = v)) r r' := by
      rintro r r' ⟨rfl, rfl⟩
      exact ⟨rfl, rfl, Or.inl ⟨Arc2.one, rfl, rfl⟩⟩
    intro r r' h h'
    have hr : r = (true, true) ∨ r = (false, true) := by revert r; decide +kernel
    have hr' : r' = (true, true) ∨ r' = (false, true) := by revert r'; decide +kernel
    rcases hr with rfl | rfl <;> rcases hr' with rfl | rfl
    · exact .refl _
    · exact .rel _ _ (hjoin _ _ ⟨rfl, rfl⟩)
    · exact .symm _ _ (.rel _ _ (hjoin _ _ ⟨rfl, rfl⟩))
    · exact .refl _
  · simp only [supportEuler, natCard_boundaryCycles_sphere, Nat.card_eq_fintype_card]
    decide +kernel

/-- Every region of the grid with four rows and four columns has one boundary cycle. -/
theorem natCard_boundaryCycles_gridFour (R : torusGridFour.Region) :
    Nat.card (torusGridFour.boundaryCycles R) = 1 :=
  natCard_quot_turn_gridFour R

/-- The 2-chain of the block of the four squares `R_{11}`, `R_{12}`, `R_{21}`, `R_{22}` of the
grid with four rows and four columns: a rectangle with the corners `c_{11}`, `c_{13}`, `c_{31}`,
`c_{33}` and the crossing `c_{22}` in its interior. -/
def chainBlock : torusGridFour.Region →₀ ℤ :=
  ⟨{(1, 1), (1, 2), (2, 1), (2, 2)},
    fun r => if r ∈ ({(1, 1), (1, 2), (2, 1), (2, 2)} : Finset (Fin 4 × Fin 4)) then 1 else 0,
    by decide⟩

/-- The generator `{c_{02}, c_{11}, c_{20}, c_{33}}`: two opposite corners of the block and two
crossings off the block. -/
def offX : Finset (Fin 4 × Fin 4) := {(0, 2), (1, 1), (2, 0), (3, 3)}

/-- The generator `{c_{02}, c_{13}, c_{20}, c_{31}}`: the two other corners of the block and the
same two crossings off the block. -/
def offY : Finset (Fin 4 × Fin 4) := {(0, 2), (1, 3), (2, 0), (3, 1)}

/-- The generator `{c_{00}, c_{11}, c_{22}, c_{33}}`: two opposite corners of the block, the
crossing `c_{22}` inside it and one crossing off the block. -/
def insideX : Finset (Fin 4 × Fin 4) := {(0, 0), (1, 1), (2, 2), (3, 3)}

/-- The generator `{c_{00}, c_{13}, c_{22}, c_{31}}`: the two other corners of the block, the
crossing `c_{22}` inside it and one crossing off the block. -/
def insideY : Finset (Fin 4 × Fin 4) := {(0, 0), (1, 3), (2, 2), (3, 1)}

/-- The block of four squares runs from `offX` to `offY` and from `insideX` to `insideY`; its
vertices are its four corners; its closure has Euler characteristic 1; the point measure is
`1/2` on its sides and `1` at the crossing `c_{22}`. -/
theorem block_values :
    chainBlock ∈ torusGridFour.piTwoZero offX offY ∧
      chainBlock ∈ torusGridFour.piTwoZero insideX insideY ∧
      torusGridFour.vertices chainBlock = {(1, 1), (1, 3), (3, 1), (3, 3)} ∧
      torusGridFour.supportEuler chainBlock = 1 ∧
      torusGridFour.pointMeasure chainBlock (1, 2) = 1 / 2 ∧
      torusGridFour.pointMeasure chainBlock (2, 2) = 1 := by
  refine ⟨?_, ?_, by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
  · simp only [piTwoZero, piTwo, Set.mem_ofPred_eq]
    decide +kernel
  · simp only [piTwoZero, piTwo, Set.mem_ofPred_eq]
    decide +kernel
  · simp only [supportEuler, natCard_boundaryCycles_gridFour, Nat.card_eq_fintype_card]
    decide +kernel

/-- The block of four squares is topologically an embedded disc. -/
theorem isEmbeddedDisc_block : torusGridFour.IsEmbeddedDisc chainBlock := by
  refine ⟨by decide +kernel, fun r r' h h' => ?_, block_values.2.2.2.1⟩
  refine (eqvGen_iff_reflTransGen _).2 (reflTransGen_of_mem_reach _ (n := 2) ?_)
  revert r r'
  decide +kernel

/-- A rectangle made of four regions: the block of four squares is an empty embedded 2n-gon
with `n = 2` from `offX` to `offY`, two generators with no coordinate inside it. -/
theorem isEmptyEmbeddedGon_block : torusGridFour.IsEmptyEmbeddedGon 2 offX offY chainBlock :=
  ⟨by unfold IsGenerator; decide +kernel, by unfold IsGenerator; decide +kernel,
    block_values.1, by decide +kernel, isEmbeddedDisc_block,
    by rw [block_values.2.2.1]; decide +kernel, by rw [block_values.2.2.1]; decide +kernel,
    by unfold IsInteriorPoint; decide +kernel⟩

/-- Between `insideX` and `insideY` the block of four squares satisfies every clause of an empty
embedded square but the last one. -/
theorem block_clauses :
    torusGridFour.IsGenerator insideX ∧ torusGridFour.IsGenerator insideY ∧
      chainBlock ∈ torusGridFour.piTwoZero insideX insideY ∧
      (∀ R, chainBlock R = 0 ∨ chainBlock R = 1) ∧ torusGridFour.IsEmbeddedDisc chainBlock ∧
      (torusGridFour.vertices chainBlock).card = 2 * 2 ∧
      ∀ v ∈ torusGridFour.vertices chainBlock, torusGridFour.pointMeasure chainBlock v = 1 / 4 :=
  ⟨by unfold IsGenerator; decide +kernel, by unfold IsGenerator; decide +kernel,
    block_values.2.1, by decide +kernel, isEmbeddedDisc_block,
    by rw [block_values.2.2.1]; decide +kernel, by rw [block_values.2.2.1]; decide +kernel⟩

/-- A generator point inside the disc: the same block of four squares is not an empty embedded
2n-gon from `insideX` to `insideY` for any `n`, since the coordinate `c_{22}` of both generators
lies in its interior. -/
theorem not_isEmptyEmbeddedGon_block :
    ∀ n : ℕ, ¬ torusGridFour.IsEmptyEmbeddedGon n insideX insideY chainBlock :=
  fun _ h => h.2.2.2.2.2.2.2 (2, 2) (Or.inl (by decide +kernel))
    (by unfold IsInteriorPoint; decide +kernel)

/-- The 2-chain of the L-shaped union of the three squares `R_{11}`, `R_{12}`, `R_{21}` of the
grid with four rows and four columns: the block without the square `R_{22}`, a hexagon whose
corner `c_{22}` is not convex. -/
def chainEll : torusGridFour.Region →₀ ℤ :=
  ⟨{(1, 1), (1, 2), (2, 1)},
    fun r => if r ∈ ({(1, 1), (1, 2), (2, 1)} : Finset (Fin 4 × Fin 4)) then 1 else 0,
    by decide⟩

/-- The generator `{c_{00}, c_{11}, c_{23}, c_{32}}`: three corners of the L-shaped union,
every second one along its boundary, and one crossing off it. -/
def ellX : Finset (Fin 4 × Fin 4) := {(0, 0), (1, 1), (2, 3), (3, 2)}

/-- The generator `{c_{00}, c_{13}, c_{22}, c_{31}}`: the three other corners of the L-shaped
union, the corner `c_{22}` which is not convex among them, and one crossing off it. -/
def ellY : Finset (Fin 4 × Fin 4) := {(0, 0), (1, 3), (2, 2), (3, 1)}

/-- The L-shaped union of three squares runs from `ellX` to `ellY`; it has six vertices, the
corner `c_{22}` among them; its closure has Euler characteristic 1; the point measure at the
corner `c_{22}` is `3/4`. -/
theorem ell_values :
    chainEll ∈ torusGridFour.piTwoZero ellX ellY ∧
      torusGridFour.vertices chainEll = {(1, 1), (1, 3), (2, 2), (2, 3), (3, 1), (3, 2)} ∧
      torusGridFour.supportEuler chainEll = 1 ∧
      torusGridFour.pointMeasure chainEll (2, 2) = 3 / 4 := by
  refine ⟨?_, by decide +kernel, ?_, by decide +kernel⟩
  · simp only [piTwoZero, piTwo, Set.mem_ofPred_eq]
    decide +kernel
  · simp only [supportEuler, natCard_boundaryCycles_gridFour, Nat.card_eq_fintype_card]
    decide +kernel

/-- The L-shaped union of three squares is topologically an embedded disc. -/
theorem isEmbeddedDisc_ell : torusGridFour.IsEmbeddedDisc chainEll := by
  refine ⟨by decide +kernel, fun r r' h h' => ?_, ell_values.2.2.1⟩
  refine (eqvGen_iff_reflTransGen _).2 (reflTransGen_of_mem_reach _ (n := 2) ?_)
  revert r r'
  decide +kernel

/-- The L-shaped union of three squares satisfies every clause of an empty embedded hexagon
from `ellX` to `ellY` but the one on the point measures of the vertices; no coordinate of the
generators lies in its interior. -/
theorem ell_clauses :
    torusGridFour.IsGenerator ellX ∧ torusGridFour.IsGenerator ellY ∧
      chainEll ∈ torusGridFour.piTwoZero ellX ellY ∧
      (∀ R, chainEll R = 0 ∨ chainEll R = 1) ∧ torusGridFour.IsEmbeddedDisc chainEll ∧
      (torusGridFour.vertices chainEll).card = 2 * 3 ∧
      ∀ p, (p ∈ ellX ∨ p ∈ ellY) → ¬ torusGridFour.IsInteriorPoint chainEll p :=
  ⟨by unfold IsGenerator; decide +kernel, by unfold IsGenerator; decide +kernel,
    ell_values.1, by decide +kernel, isEmbeddedDisc_ell,
    by rw [ell_values.2.1]; decide +kernel, by unfold IsInteriorPoint; decide +kernel⟩

/-- A corner of measure `3/4`: the L-shaped union of three squares is not an empty embedded
2n-gon from `ellX` to `ellY` for any `n`, since at its corner `c_{22}`, a vertex, the point
measure is `3/4` and not `1/4`. -/
theorem not_isEmptyEmbeddedGon_ell :
    ∀ n : ℕ, ¬ torusGridFour.IsEmptyEmbeddedGon n ellX ellY chainEll :=
  fun _ h => absurd
    ((h.2.2.2.2.2.2.1 (2, 2) (by rw [ell_values.2.1]; decide +kernel)).symm.trans
      ell_values.2.2.2) (by norm_num)

/-- The point measure of a chain with coefficients 0 and 1 is at most 1. -/
theorem pointMeasure_le_one (D : PointedHeegaardDiagram) (φ : D.Region →₀ ℤ)
    (h01 : ∀ R, φ R = 0 ∨ φ R = 1) (p : D.Point) : D.pointMeasure φ p ≤ 1 := by
  unfold pointMeasure
  simp only [Fintype.sum_bool]
  rcases h01 (D.corner p true true) with h1 | h1 <;>
  rcases h01 (D.corner p true false) with h2 | h2 <;>
  rcases h01 (D.corner p false true) with h3 | h3 <;>
  rcases h01 (D.corner p false false) with h4 | h4 <;>
  simp [h1, h2, h3, h4] <;> norm_num

/-- Emptiness: at a coordinate of `x` or of `y` the point measure of an empty embedded 2n-gon
is less than 1, that is, not all four quadrants at the coordinate lie in it. -/
theorem pointMeasure_lt_one_of_isEmptyEmbeddedGon (D : PointedHeegaardDiagram)
    [DecidableEq D.Point] {n : ℕ} {x y : Finset D.Point} {φ : D.Region →₀ ℤ}
    (h : D.IsEmptyEmbeddedGon n x y φ) {p : D.Point} (hp : p ∈ x ∨ p ∈ y) :
    D.pointMeasure φ p < 1 :=
  lt_of_le_of_ne (pointMeasure_le_one D φ h.2.2.2.1 p) fun h1 =>
    h.2.2.2.2.2.2.2 p hp ((isInteriorPoint_iff_pointMeasure_eq_one D φ h.2.2.2.1 p).2 h1)

/-- Convex corners: the point measure of an empty embedded 2n-gon is `3/4` at no crossing. -/
theorem pointMeasure_ne_of_isEmptyEmbeddedGon (D : PointedHeegaardDiagram)
    [DecidableEq D.Point] {n : ℕ} {x y : Finset D.Point} {φ : D.Region →₀ ℤ}
    (h : D.IsEmptyEmbeddedGon n x y φ) (p : D.Point) : D.pointMeasure φ p ≠ 3 / 4 := fun h3 => by
  have h4 := h.2.2.2.2.2.2.1 p (by unfold vertices; simp [h3])
  rw [h3] at h4
  norm_num at h4

/-- At a crossing that is neither a vertex nor a pinch point of a chain with coefficients 0 and
1, the chain does not change across the α circle or does not change across the β circle. -/
theorem corner_eq_or_corner_eq (D : PointedHeegaardDiagram) (φ : D.Region →₀ ℤ)
    (h01 : ∀ R, φ R = 0 ∨ φ R = 1) (p : D.Point)
    (hpinch : ¬ ((φ (D.corner p true true) = 1 ↔ φ (D.corner p false false) = 1) ∧
      (φ (D.corner p true false) = 1 ↔ φ (D.corner p false true) = 1) ∧
      (φ (D.corner p true true) = 1 ↔ ¬ φ (D.corner p true false) = 1)))
    (hv : p ∉ D.vertices φ) :
    (∀ t, φ (D.corner p true t) = φ (D.corner p false t)) ∨
      ∀ s, φ (D.corner p s true) = φ (D.corner p s false) := by
  have hv' : ¬ (D.pointMeasure φ p = 1 / 4 ∨ D.pointMeasure φ p = 3 / 4) := by
    simpa [vertices] using hv
  unfold pointMeasure at hv'
  simp only [Fintype.sum_bool] at hv'
  rcases h01 (D.corner p true true) with h1 | h1 <;>
  rcases h01 (D.corner p true false) with h2 | h2 <;>
  rcases h01 (D.corner p false true) with h3 | h3 <;>
  rcases h01 (D.corner p false false) with h4 | h4 <;>
  simp [h1, h2, h3, h4] at hpinch hv' ⊢ <;> norm_num at hv'

/-- The page takes `n` positive; the definition admits `n = 0`. On a diagram in which every α
circle meets every β circle this adds nothing: an empty embedded 2n-gon has `n ≥ 1`. Without
vertices the boundary of the support would run along whole circles; it holds an α arc and a β
arc, since each component of Σ ∖ β and of Σ ∖ α holds a basepoint, of coefficient 0; the two
circles meet, and at their common point the chain would change across both. -/
theorem pos_of_isEmptyEmbeddedGon (D : PointedHeegaardDiagram) [DecidableEq D.Point]
    (hmeet : ∀ i j, ∃ p, D.alphaOf p = i ∧ D.betaOf p = j) {n : ℕ} {x y : Finset D.Point}
    {φ : D.Region →₀ ℤ} (h : D.IsEmptyEmbeddedGon n x y φ) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  swap
  · exact hn
  exfalso
  obtain ⟨-, -, ⟨-, hw⟩, h01, ⟨hpinch, -, heuler⟩, hcard, -, -⟩ := h
  have hv0 : D.vertices φ = ∅ := Finset.card_eq_zero.1 (by simpa using hcard)
  have hAB : ∀ p, (∀ t, φ (D.corner p true t) = φ (D.corner p false t)) ∨
      ∀ s, φ (D.corner p s true) = φ (D.corner p s false) := fun p =>
    corner_eq_or_corner_eq D φ h01 p (hpinch p) (by
      rw [hv0]
      exact Finset.notMem_empty p)
  obtain ⟨R, hR⟩ : ∃ R, φ R = 1 := by
    by_contra hne
    replace hne := not_exists.1 hne
    have e1 : Finset.univ.filter (fun R => φ R = 1) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun R _ => hne R
    have e2 : IsEmpty {a // (D.alphaEnds a).isSome ∧
        (φ (D.alphaLeft a) = 1 ∨ φ (D.alphaRight a) = 1)} :=
      ⟨fun a => a.2.2.elim (hne _) (hne _)⟩
    have e3 : IsEmpty {b // (D.betaEnds b).isSome ∧
        (φ (D.betaLeft b) = 1 ∨ φ (D.betaRight b) = 1)} :=
      ⟨fun b => b.2.2.elim (hne _) (hne _)⟩
    have e4 : IsEmpty {p // ∃ s t, φ (D.corner p s t) = 1} :=
      ⟨fun p => let ⟨_, _, h⟩ := p.2; hne _ h⟩
    unfold supportEuler at heuler
    rw [e1, Finset.sum_empty, Nat.card_of_isEmpty, Nat.card_of_isEmpty, Nat.card_of_isEmpty]
      at heuler
    simp at heuler
  obtain ⟨b, hb⟩ : ∃ b, φ (D.betaLeft b) ≠ φ (D.betaRight b) := by
    by_contra hne
    replace hne : ∀ b, φ (D.betaLeft b) = φ (D.betaRight b) := fun b =>
      not_not.1 (not_exists.1 hne b)
    obtain ⟨i, hi, -⟩ := D.existsUnique_alpha R
    have hconst : ∀ u v, EqvGen (fun x y => ∃ b, D.betaLeft b = x ∧ D.betaRight b = y) u v →
        φ u = φ v := by
      intro u v huv
      induction huv with
      | rel u v huv =>
        obtain ⟨b, rfl, rfl⟩ := huv
        exact hne b
      | refl u => rfl
      | symm u v _ ih => exact ih.symm
      | trans u v w _ _ ih1 ih2 => exact ih1.trans ih2
    have hRi := hconst _ _ hi
    rw [hR, hw i] at hRi
    exact one_ne_zero hRi
  obtain ⟨a, ha⟩ : ∃ a, φ (D.alphaLeft a) ≠ φ (D.alphaRight a) := by
    by_contra hne
    replace hne : ∀ a, φ (D.alphaLeft a) = φ (D.alphaRight a) := fun a =>
      not_not.1 (not_exists.1 hne a)
    obtain ⟨i, hi, -⟩ := D.existsUnique_beta R
    have hconst : ∀ u v, EqvGen (fun x y => ∃ a, D.alphaLeft a = x ∧ D.alphaRight a = y) u v →
        φ u = φ v := by
      intro u v huv
      induction huv with
      | rel u v huv =>
        obtain ⟨a, rfl, rfl⟩ := huv
        exact hne a
      | refl u => rfl
      | symm u v _ ih => exact ih.symm
      | trans u v w _ _ ih1 ih2 => exact ih1.trans ih2
    have hRi := hconst _ _ hi
    rw [hR, hw i] at hRi
    exact one_ne_zero hRi
  have hα : ∀ a', D.alphaCircle a = D.alphaCircle a' →
      φ (D.alphaLeft a') ≠ φ (D.alphaRight a') := by
    intro a' haa'
    have hcyc := D.alpha_oneCycle a a' haa'
    clear haa'
    induction hcyc with
    | refl => exact ha
    | tail _ hstep ih =>
      obtain ⟨p, q, r, hx, hy⟩ := hstep
      have h1 := D.alpha_corner _ p q hx
      have h2 := D.alpha_corner _ q r hy
      rw [h2.1, h2.2.1]
      rw [h1.2.2.1, h1.2.2.2] at ih
      rcases hAB q with hA | hB
      · exact absurd (hA _) ih
      · cases hq : D.positive q <;> simp only [hq, Bool.not_true, Bool.not_false] at ih ⊢
        · rw [hB true, hB false]
          exact ih
        · rw [← hB true, ← hB false]
          exact ih
  have hβ : ∀ b', D.betaCircle b = D.betaCircle b' →
      φ (D.betaLeft b') ≠ φ (D.betaRight b') := by
    intro b' hbb'
    have hcyc := D.beta_oneCycle b b' hbb'
    clear hbb'
    induction hcyc with
    | refl => exact hb
    | tail _ hstep ih =>
      obtain ⟨p, q, r, hx, hy⟩ := hstep
      have h1 := D.beta_corner _ p q hx
      have h2 := D.beta_corner _ q r hy
      rw [h2.1, h2.2.1]
      rw [h1.2.2.1, h1.2.2.2] at ih
      rcases hAB q with hA | hB
      · cases hq : D.positive q <;> simp only [hq, Bool.not_true, Bool.not_false] at ih ⊢
        · rw [← hA true, ← hA false]
          exact ih
        · rw [hA true, hA false]
          exact ih
      · exact absurd (hB _) ih
  obtain ⟨p, hpa, hpb⟩ := hmeet (D.alphaCircle a) (D.betaCircle b)
  obtain ⟨a', ⟨q, ha'⟩, -⟩ := D.alpha_tail p
  obtain ⟨b', ⟨q', hb'⟩, -⟩ := D.beta_tail p
  have h1 := hα a' (by rw [← (D.alphaEnds_circle a' p q ha').1, hpa])
  have h2 := hβ b' (by rw [← (D.betaEnds_circle b' p q' hb').1, hpb])
  rw [(D.alpha_corner a' p q ha').1, (D.alpha_corner a' p q ha').2.1] at h1
  rw [(D.beta_corner b' p q' hb').1, (D.beta_corner b' p q' hb').2.1] at h2
  rcases hAB p with hA | hB
  · exact h1 (hA _)
  · exact h2 (hB _)

/-- In the grid diagram `torusGridFour` every α circle meets every β circle, so that its empty
embedded 2n-gons have `n ≥ 1`. -/
theorem pos_of_isEmptyEmbeddedGon_gridFour {n : ℕ} {x y : Finset (Fin 4 × Fin 4)}
    {φ : torusGridFour.Region →₀ ℤ} (h : torusGridFour.IsEmptyEmbeddedGon n x y φ) : 0 < n :=
  pos_of_isEmptyEmbeddedGon torusGridFour (by decide +kernel) h

end PointedHeegaardDiagram.EmptyPolygonChecks
