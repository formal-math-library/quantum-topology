/-
Tests for the Euler characteristic and shadow state sums.
-/
import Canon.Lemmas.CraneYetter.QuantumSl2
import Canon.Lemmas.FurtherTheory.ShadowFrames.FrameIndependence
import Canon.Lemmas.FurtherTheory.ShadowSingularEdge
import Canon.Lemmas.FurtherTheory.ShadowStateSum.Choices
import Canon.Lemmas.SimplicialComplex.EulerCharacteristicSpace
import Canon.Lemmas.TensorCat.PointedClasses
import Canon.Lemmas.Topology.PiecewiseLinear.ShadowModelTables
import Canon.Lemmas.Topology.PiecewiseLinear.ShadowPointed
import Canon.Lemmas.Topology.PiecewiseLinear.TetrahedralSphere
import Canon.Topology.PiecewiseLinear.Shadow.StateSum
import Mathlib.Algebra.Category.ModuleCat.Simple

/-!
# Tests for shadow state sums

* A triangle has Euler characteristic `1`, the boundary of a tetrahedron `2`, three cones on a
  circle `3`, the suspended tetrahedral graph `4`; the value is that of the polyhedron, the
  alternating sum of its Betti numbers.
* Three cones on a circle give the dimension of the multiplicity space of the circle, whatever the
  listings: `1` for admissible colours and `0` otherwise.
* The suspended tetrahedral graph with a fermion cycle gives `-1`.
* A surface gives the sum over the colours of `dim ^ χ * r ^ g`; spheres of gleam `1`, `0`, `-1`
  and the three discs on a circle with gleams `0` give, times their powers of `D` and `Δ`, the
  invariants of the boundaries of their thickenings.
* The boundary of a tetrahedron, flat in a box, has the sum of the squares of the dimensions; with
  the anyons over `ℤ/7` that is `3`, and with fermions `2`.
* A reversed triangle has the dual colour, and roots that differ on duals give no state sum.
* Bases, listings, first ends and numberings do not matter: dual vectors pair as the identity
  matrix, relisting is an action, and all frames give the same state sum.
* However the three discs on the circle are oriented their sum is `9`, and without singular
  points triangulations, orientations and frames do not matter at all.
* With the trivial twist the sphere has `2` as its only state sum, and on super lines `2`, so
  that its region counts with Euler characteristic `2`.
* A gleam of one half is read as the exponent `1` of `r`, a gleam of one as `2`.
* With quantum `sl₂` at `exp (2πi/16)`, of dimensions `1, √2, 1`, the sphere has the sum
  `D² = 4`, and a sphere of gleam one carries the twist to the first power.
* The empty polyhedron and the sphere with a point outside the box have no state sum, nor has a
  category with a wrong root or a twist that is not balanced.
* The colours are finitely many, and so are the simplices of a triangulation: a polyhedron with a
  sum is compact. A triangle has the colour of its region: over one triangulation every frame and
  every map that sends the triangles to their regions give the state sum.
-/

namespace Geometry.SimplicialComplex.StateSumSanity

open CategoryTheory MonoidalCategory TensorCat TensorCat.Pointed TensorCat.Pointed.ShadowModels
  TriangleModel ShadowModels PointedShadow

theorem eulerChar_complex {n : ℕ} (Δ : Finset (Finset (Fin n))) :
    (complex Δ).eulerChar =
      ∑ u ∈ Finset.univ.filter (fun u : Finset (Fin n) => u.Nonempty ∧ ∃ t ∈ Δ, u ⊆ t),
        (-1 : ℤ) ^ (u.card + 1) := by
  classical
  have h : (complex Δ).faces = ((Finset.univ.filter
      (fun u : Finset (Fin n) => u.Nonempty ∧ ∃ t ∈ Δ, u ⊆ t)).image (fun u => u.image pt) :
        Set (Finset (Fin n →₀ ℝ))) := by
    ext s
    simp [mem_faces_iff]
  rw [eulerChar, finsum_subtype_eq_finsum_cond (f := fun s : Finset (Fin n →₀ ℝ) =>
      (-1 : ℤ) ^ (s.card + 1)) (fun s => s ∈ (complex Δ).faces),
    finsum_cond_eq_sum_of_cond_iff (t := ((Finset.univ.filter
      (fun u : Finset (Fin n) => u.Nonempty ∧ ∃ t ∈ Δ, u ⊆ t)).image fun u => u.image pt)) _
      (fun {s} _ => by rw [h]; exact Finset.mem_coe),
    Finset.sum_image fun a _ c _ h => Finset.image_injective pt_injective h]
  exact Finset.sum_congr rfl fun u _ => by
    rw [Finset.card_image_of_injective _ pt_injective]

/-- A triangle. -/
theorem eulerChar_triangle : (complex ({{0, 1, 2}} : Finset (Finset (Fin 3)))).eulerChar = 1 := by
  rw [eulerChar_complex]; decide

/-- The boundary of a tetrahedron. -/
theorem eulerChar_sphere :
    (complex ({{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} :
      Finset (Finset (Fin 4)))).eulerChar = 2 := by
  rw [eulerChar_complex]; decide

/-- The Euler characteristic of a finite complex is that of its polyhedron, the alternating sum of
the Betti numbers. -/
theorem eulerChar_eq_eulerCharacteristic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) :
    K.eulerChar = AlgebraicTopology.eulerCharacteristic K.space := by
  obtain ⟨-, -, h⟩ := K.exists_isHomologyFinite_and_eulerCharacteristic_space hK
  rw [h, eulerChar, finsum_subtype_eq_finsum_cond (f := fun s : Finset E =>
    (-1 : ℤ) ^ (s.card + 1))]
  exact finsum_mem_eq_finite_toFinset_sum _ hK

/-- Three discs on a circle. -/
theorem eulerChar_cones : coneComplex₃.eulerChar = 3 := by
  rw [eulerChar_complex]; decide

/-- The suspension of the tetrahedral graph. -/
theorem eulerChar_suspension : suspension.eulerChar = 4 := by
  rw [eulerChar_complex]; decide +kernel

/-- Seen from the other end an ordered triangle has the dual colour. -/
theorem germLeg_reverse {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {T : SimplicialComplex ℝ E} {ι : Type*} (ε : T.RegionOrientation) (col : Finset E → ι)
    {w x y : E} (h : T.IsOrderedFace ![w, x, y]) :
    germLeg ε col x w y = negLeg (germLeg ε col w x y) := by
  have hc : ({x, w, y} : Finset E) = {w, x, y} := Finset.insert_comm x w {y}
  have hs : ε.toFun ![x, w, y] = -ε.toFun ![w, x, y] := by
    rw [show ![x, w, y] = ![w, x, y] ∘ Equiv.swap (0 : Fin 3) 1 from
      funext fun i => by fin_cases i <;> simp [Equiv.swap_apply_of_ne_of_ne], ε.toFun_comp_perm]
    simp
  refine Prod.ext (by simp only [germLeg, hc]) ?_
  simp only [germLeg, hs]
  rcases ε.toFun_eq_one_or _ h with e | e <;> simp [e]

theorem singular_cones (i j : Fin 6) :
    coneComplex₃.IsSingularEdge (pt i) (pt j) ↔ j ∈ nbrs coneTriangles i := by
  rw [isSingularEdge_iff card_coneTriangles]
  simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨a, c, ha, hc, h⟩ => pt_injective ha ▸ pt_injective hc ▸ h,
    fun h => ⟨i, j, rfl, rfl, h⟩⟩

theorem singular_suspension (i j : Fin 6) :
    suspension.IsSingularEdge (pt i) (pt j) ↔ j ∈ nbrs suspensionTriangles i := by
  rw [isSingularEdge_iff card_suspensionTriangles]
  simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨a, c, ha, hc, h⟩ => pt_injective ha ▸ pt_injective hc ▸ h,
    fun h => ⟨i, j, rfl, rfl, h⟩⟩

/-- The anyons have dimension `1`. -/
theorem ribbonScalarDim_anyons (i : ZMod 3) :
    ribbonScalarDim (ZMod 7) (autOfUnits (b := bicharThree) bicharThree.quadratic) (anyons i) =
      1 := by
  rw [ribbonScalarDim_autOfUnits, ← Units.val_mul, Bicharacter.quadratic_mul_neg, Units.val_one]

/-- The cone of a triangle of three cones: `0` for the cone from `4`, then `1` from `3`, `2` from
`5`. -/
noncomputable def coneRegion (t : Finset (Fin 6 →₀ ℝ)) : Fin 3 :=
  open Classical in if pt 4 ∈ t then 0 else if pt 3 ∈ t then 1 else 2

/-- The signs of the three cones, those marked by `f` turned round. -/
def turnedSign (f : Fin 3 → Bool) (v : Fin 3 → Fin 6) : ℤ :=
  if f (if v 0 = 4 ∨ v 1 = 4 ∨ v 2 = 4 then 0 else if v 0 = 3 ∨ v 1 = 3 ∨ v 2 = 3 then 1 else 2)
    then -coneSign v else coneSign v

/-- The cones with the regions marked by `f` turned round: every orientation of the three discs. -/
noncomputable def turnedOrientation (f : Fin 3 → Bool) : coneComplex₃.RegionOrientation :=
  TriangleModel.orientation card_coneTriangles (turnedSign f)
    (fun a _ _ => by unfold turnedSign coneSign; split_ifs <;> simp)
    (by revert f; decide +kernel) (by revert f; decide +kernel)

theorem turnedOrientation_none : turnedOrientation (fun _ => false) = coneOrientation := by
  have h : turnedSign (fun _ => false) = coneSign := funext fun v => if_neg (by simp)
  simp [turnedOrientation, coneOrientation, h]

/-- The signed colours that add up to `0`. -/
def turnedSum (f : Fin 3 → Bool) (a : Fin 3 → ZMod 3) : ZMod 3 :=
  ∑ Y, if f Y then -a Y else a Y

/-- The leg in the triangle of three numbers. -/
def coneLeg (f : Fin 3 → Bool) (a : Fin 3 → ZMod 3) (i j l : Fin 6) : ZMod 3 × Bool :=
  (a (if i = 4 ∨ j = 4 ∨ l = 4 then 0 else if i = 3 ∨ j = 3 ∨ l = 3 then 1 else 2),
    decide (Function.Injective ![i, j, l] ∧ (∃ t ∈ coneTriangles,
      Finset.univ.image ![i, j, l] ⊆ t) ∧ turnedSign f ![i, j, l] = 1))

theorem germLeg_cones (f : Fin 3 → Bool) (a : Fin 3 → ZMod 3) (i j l : Fin 6) :
    germLeg (turnedOrientation f) (a ∘ coneRegion) (pt i) (pt j) (pt l) = coneLeg f a i j l := by
  classical
  have e : (![pt i, pt j, pt l] : Fin 3 → Fin 6 →₀ ℝ) = pt ∘ ![i, j, l] := by
    ext m; fin_cases m <;> rfl
  unfold germLeg coneLeg coneRegion
  refine Prod.ext ?_ ?_
  · simp [pt_injective.eq_iff, eq_comm]
  · simp only [turnedOrientation, TriangleModel.orientation, e]
    refine decide_eq_decide.2 ?_
    by_cases h : coneComplex₃.IsOrderedFace (pt ∘ ![i, j, l])
    · rw [if_pos h]
      obtain ⟨v, ha, hai, hat⟩ := (isOrderedFace_iff _ _).1 h
      obtain rfl : ![i, j, l] = v := funext fun m => pt_injective (congrFun ha m)
      have e' : idx ∘ pt ∘ ![i, j, l] = ![i, j, l] := funext fun m => idx_pt _
      rw [e']
      exact ⟨fun h => ⟨hai, hat, h⟩, fun h => h.2.2⟩
    · rw [if_neg h]
      exact iff_of_false (by norm_num) fun h' => h ((isOrderedFace_iff _ _).2
        ⟨_, rfl, h'.1, h'.2.1⟩)

/-- Whatever the listings, three cones of colours that add up to `0` give `1`, the dimension of the
multiplicity space of the circle. -/
theorem vertexEdgeFactor_cones_turned (f : Fin 3 → Bool) (a : Fin 3 → ZMod 3)
    (ha : turnedSum f a = 0) :
    vertexEdgeFactor (ZMod 7) (autOfUnits (b := bicharThree) bicharThree.quadratic) anyons
      (fun i => if i = 0 then 1 else 4) (turnedOrientation f) coneFrame (a ∘ coneRegion) = 1 := by
  classical
  have hfirst : ∀ i j : Fin 6, coneComplex₃.IsSingularEdge (pt i) (pt j) ∧
      coneFrame.isFirst (pt i) (pt j) ↔ j ∈ nbrs coneTriangles i ∧ coneFirst i j = true := by
    intro i j
    simp [singular_cones, coneFrame, TriangleModel.frame]
  have hadm : ∀ e : FirstEnds coneFrame, IsAdmissible (anyons)
      (germLeg (turnedOrientation f) (a ∘ coneRegion) e.1.1 e.1.2 (coneFrame.side e.1.1 e.1.2 0))
      (germLeg (turnedOrientation f) (a ∘ coneRegion) e.1.1 e.1.2 (coneFrame.side e.1.1 e.1.2 1))
      (germLeg (turnedOrientation f) (a ∘ coneRegion) e.1.1 e.1.2
        (coneFrame.side e.1.1 e.1.2 2)) := by
    rintro ⟨⟨w, x⟩, h⟩
    obtain ⟨i, j, rfl, rfl, -⟩ := (isSingularEdge_iff card_coneTriangles w x).1 h.1
    have h' := (hfirst i j).1 h
    simp only [IsAdmissible, coneFrame, TriangleModel.frame, idx_pt, germLeg_cones]
    clear h
    revert h' i j
    revert ha a f
    decide +kernel
  let u := uniqueStates (k := ZMod 7) anyons hadm
  rw [vertexEdgeFactor, finsum_unique,
    finprod_valence {0, 1, 2} (fun w => (coneComplex₃.branches w).ncard = 2) pt pt_injective
      (fun w => ?_),
    finprod_valence (∅ : Finset (Fin 6)) (fun w => (coneComplex₃.branches w).ncard = 4) pt
      pt_injective (fun w => ?_)]
  rotate_left
  · show (coneComplex₃.branches w).ncard = 4 ↔ _
    constructor
    · intro hw
      obtain ⟨i, rfl⟩ := exists_pt_of_branches card_coneTriangles (w := w)
        (ne_of_eq_of_ne hw (by norm_num))
      rw [ncard_branches_pt card_coneTriangles] at hw
      exact absurd hw (by revert i; decide +kernel)
    · rintro ⟨i, hi, rfl⟩
      simp at hi
  · show (coneComplex₃.branches w).ncard = 2 ↔ _
    constructor
    · intro hw
      obtain ⟨i, rfl⟩ := exists_pt_of_branches card_coneTriangles (w := w)
        (ne_of_eq_of_ne hw (by norm_num))
      rw [ncard_branches_pt card_coneTriangles] at hw
      exact ⟨i, by revert hw i; decide +kernel, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rw [ncard_branches_pt card_coneTriangles]
      revert hi i; decide +kernel
  simp only [Finset.prod_empty, mul_one, Finset.prod_insert, Finset.mem_insert,
    Finset.mem_singleton, Finset.prod_singleton, Fin.reduceEq, or_self, not_false_eq_true,
    pairValue, multiplicityPairing_eq]
  generalize (default :
    EdgeStates (ZMod 7) anyons (turnedOrientation f) coneFrame (a ∘ coneRegion)) = s
  have hp : ∀ i l, coneFrame.pairNumbering (pt i) l = pt (conePair i l) := fun i l => by
    simp [coneFrame, TriangleModel.frame]
  have hside : ∀ i j l, coneFrame.side (pt i) (pt j) l = pt (coneSide i j l) := fun i j l => by
    simp [coneFrame, TriangleModel.frame]
  set A : (Fin 6 →₀ ℝ) → (Fin 6 →₀ ℝ) → ZMod 7 := fun w x => scalar (germVector (ZMod 7)
    (autOfUnits (b := bicharThree) bicharThree.quadratic) anyons
    (fun i => if i = 0 then 1 else 4) (turnedOrientation f) coneFrame (a ∘ coneRegion) s w x)
    with hA
  have hcap : ∀ ℓ : ZMod 3 × Bool, capFactor anyons bicharThree.quadratic ℓ = 1 := by
    rintro ⟨i, _ | _⟩
    · rfl
    · rw [capFactor, if_pos rfl, ← Units.val_mul, Bicharacter.quadratic_mul_neg]; rfl
  rw [scalar_recast anyons, scalar_recast anyons, scalar_recast anyons]
  · simp only [hcap, mul_one]
    show A (pt 0) (coneFrame.pairNumbering (pt 0) 0) * A (pt 0) (coneFrame.pairNumbering (pt 0) 1) *
      (A (pt 1) (coneFrame.pairNumbering (pt 1) 0) * A (pt 1) (coneFrame.pairNumbering (pt 1) 1) *
      (A (pt 2) (coneFrame.pairNumbering (pt 2) 0) *
        A (pt 2) (coneFrame.pairNumbering (pt 2) 1))) = 1
    simp only [hp]
    have key : ∀ i j, (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) →
        A (pt i) (pt j) * A (pt j) (pt i) = 1 := by
      intro i j hij
      have hf : coneComplex₃.IsSingularEdge (pt i) (pt j) ∧ coneFrame.isFirst (pt i) (pt j) := by
        rw [hfirst]; revert hij i j; decide +kernel
      have hn : ¬(coneComplex₃.IsSingularEdge (pt j) (pt i) ∧
          coneFrame.isFirst (pt j) (pt i)) := by
        rw [hfirst]; clear hf; revert hij i j; decide +kernel
      have had := hadm ⟨(pt i, pt j), hf⟩
      simp only [hA]
      rw [scalar_germVector_first anyons _ _ s hf, scalar_germVector_second anyons _ _ s hn hf]
      set d := dualGermVector (ZMod 7) (autOfUnits (b := bicharThree) bicharThree.quadratic)
        anyons (Module.Free.chooseBasis (ZMod 7)
          (germSpace anyons (turnedOrientation f) coneFrame (a ∘ coneRegion) (pt i) (pt j)))
        (s ⟨(pt i, pt j), hf⟩) with hd
      have hds : scalar d = _ := scalar_dualGermVector anyons bicharThree.quadratic had _ _
      simp only [hcap, mul_one] at hds
      have h0 := scalar_basis_ne_zero anyons (Module.Free.chooseBasis (ZMod 7)
          (germSpace anyons (turnedOrientation f) coneFrame (a ∘ coneRegion) (pt i) (pt j)))
        (s ⟨(pt i, pt j), hf⟩)
      have hr := scalar_relist anyons (fun i : ZMod 3 => if i = 0 then (1 : ZMod 7) else 4) pt
        pt_injective (germLeg (turnedOrientation f) (a ∘ coneRegion) (pt j) (pt i))
        (fun l => coneLeg f a j i l) (fun l => germLeg_cones f a j i l)
        (fun m => coneSide i j m.rev) (coneSide j i)
        (by clear * - hij; revert hij i j; decide +kernel)
        (p := ![coneFrame.side (pt i) (pt j) 2, coneFrame.side (pt i) (pt j) 1,
          coneFrame.side (pt i) (pt j) 0])
        (q := coneFrame.side (pt j) (pt i))
        (by funext m; fin_cases m <;> simp [hside])
        (by funext m; simp [hside]) (recast anyons d)
      rw [hr, scalar_recast anyons
          (by simp only [Matrix.cons_val, hside, germLeg_cones, negLeg]
              clear * - hij; try clear u hadm; revert hij i j a f; decide +kernel)
          (by simp only [Matrix.cons_val, hside, germLeg_cones, negLeg]
              clear * - hij; try clear u hadm; revert hij i j a f; decide +kernel)
          (by simp only [Matrix.cons_val, hside, germLeg_cones, negLeg]
              clear * - hij; try clear u hadm; revert hij i j a f; decide +kernel), hds]
      have h1 : relistFactor anyons (fun i : ZMod 3 => if i = 0 then (1 : ZMod 7) else 4)
          (fun l => coneLeg f a j i l) (fun m => coneSide i j m.rev) (coneSide j i) = 1 := by
        clear * - hij ha
        try clear u hadm
        rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert ha a f <;> decide +kernel
      rw [h1, one_mul]
      exact mul_inv_cancel₀ h0
    show A (pt 0) (pt 1) * A (pt 0) (pt 2) * (A (pt 1) (pt 0) * A (pt 1) (pt 2) *
      (A (pt 2) (pt 0) * A (pt 2) (pt 1))) = 1
    linear_combination (A (pt 0) (pt 2) * A (pt 2) (pt 0) * (A (pt 1) (pt 2) * A (pt 2) (pt 1))) *
      key 0 1 (by decide) + (A (pt 1) (pt 2) * A (pt 2) (pt 1)) * key 0 2 (by decide) +
      key 1 2 (by decide)
  all_goals
    simp only [hp, hside, germLeg_cones, negLeg]
    clear * -
    try clear u hadm
    revert a f
    decide +kernel

/-- Whatever the listings, three cones of colours that add up to `0` give `1`, the dimension of the
multiplicity space of the circle. -/
theorem vertexEdgeFactor_cones_admissible (a : Fin 3 → ZMod 3) (ha : a 0 + a 1 + a 2 = 0) :
    vertexEdgeFactor (ZMod 7) (autOfUnits (b := bicharThree) bicharThree.quadratic) anyons
      (fun i => if i = 0 then 1 else 4) coneOrientation coneFrame (a ∘ coneRegion) = 1 := by
  rw [← turnedOrientation_none]
  exact vertexEdgeFactor_cones_turned _ a (by simpa [turnedSum, Fin.sum_univ_three] using ha)

/-- Whatever the listings, three cones of colours `0, 1, 2` give `1`, the dimension of the
multiplicity space of the circle. -/
theorem vertexEdgeFactor_cones :
    vertexEdgeFactor (ZMod 7) (autOfUnits (b := bicharThree) bicharThree.quadratic) anyons
      (fun i => if i = 0 then 1 else 4) coneOrientation coneFrame coneColour = 1 := by
  classical
  have e : coneColour = ![0, 1, 2] ∘ coneRegion := funext fun t => by
    simp only [coneColour, coneRegion, Function.comp]
    split_ifs <;> rfl
  rw [e]
  exact vertexEdgeFactor_cones_admissible _ (by decide)

/-- Colours that admit nothing on the circle give `0`. -/
theorem vertexEdgeFactor_cones_turned_zero (f : Fin 3 → Bool) (a : Fin 3 → ZMod 3)
    (ha : turnedSum f a ≠ 0) :
    vertexEdgeFactor (ZMod 7) (autOfUnits (b := bicharThree) bicharThree.quadratic) anyons
      (fun i => if i = 0 then 1 else 4) (turnedOrientation f) coneFrame (a ∘ coneRegion) = 0 := by
  classical
  have h : coneComplex₃.IsSingularEdge (pt 0) (pt 1) ∧ coneFrame.isFirst (pt 0) (pt 1) :=
    ⟨(singular_cones 0 1).2 (by decide), by simp [coneFrame, TriangleModel.frame, coneFirst]⟩
  have : IsEmpty (EdgeStates (ZMod 7) anyons (turnedOrientation f) coneFrame (a ∘ coneRegion)) :=
      ⟨fun s => by
    refine scalar_basis_ne_zero anyons (Module.Free.chooseBasis (ZMod 7)
      (germSpace anyons (turnedOrientation f) coneFrame (a ∘ coneRegion) (pt 0) (pt 1)))
      (s ⟨(pt 0, pt 1), h⟩) (scalar_eq_zero _ ?_)
    simp only [coneFrame, TriangleModel.frame, idx_pt, germLeg_cones]
    clear * - ha
    revert ha a f
    decide +kernel⟩
  rw [vertexEdgeFactor]
  exact finsum_of_isEmpty _

/-- So they do with the orientations as they come. -/
theorem vertexEdgeFactor_cones_inadmissible (a : Fin 3 → ZMod 3) (ha : a 0 + a 1 + a 2 ≠ 0) :
    vertexEdgeFactor (ZMod 7) (autOfUnits (b := bicharThree) bicharThree.quadratic) anyons
      (fun i => if i = 0 then 1 else 4) coneOrientation coneFrame (a ∘ coneRegion) = 0 := by
  rw [← turnedOrientation_none]
  exact vertexEdgeFactor_cones_turned_zero _ a (by simpa [turnedSum, Fin.sum_univ_three] using ha)

/-- The colours `0, 1, 1` admit nothing on the circle. -/
theorem vertexEdgeFactor_cones_zero :
    vertexEdgeFactor (ZMod 7) (autOfUnits (b := bicharThree) bicharThree.quadratic) anyons
      (fun i => if i = 0 then 1 else 4) coneOrientation coneFrame
      (fun t => open Classical in if pt 4 ∈ t then 0 else 1) = 0 := by
  classical
  have e : (fun t : Finset (Fin 6 →₀ ℝ) => if pt 4 ∈ t then (0 : ZMod 3) else 1) =
      ![0, 1, 1] ∘ coneRegion := funext fun t => by
    simp only [coneRegion, Function.comp]
    split_ifs <;> rfl
  rw [e]
  exact vertexEdgeFactor_cones_inadmissible _ (by decide)

/-- The shadow of three discs on a circle, with gleams `0`: of the colourings of the three discs
nine are admissible, each of weight `1`, and the sum is `9`, which is `D ^ 4`, as the boundary
`#² (S² × S¹)` of the thickening, of invariant `D = Δ ^ 0 * D ^ (-3) * D ^ 4`, asks. -/
theorem shadowStateSum_cones :
    shadowStateSum (ZMod 7) (autOfUnits (b := bicharThree) bicharThree.quadratic) anyons
      (fun i => if i = 0 then 1 else 4) coneOrientation coneFrame coneRegion (fun _ => 1)
      (fun _ => 0) = 9 := by
  classical
  have e : ∀ φ : Fin 3 → ZMod 3,
      (∏ᶠ Y : Fin 3, ribbonScalarDim (ZMod 7)
          (autOfUnits (b := bicharThree) bicharThree.quadratic) (anyons (φ Y)) ^ (1 : ℤ) *
          (if φ Y = 0 then (1 : ZMod 7) else 4) ^ (0 : ℤ)) *
        vertexEdgeFactor (ZMod 7) (autOfUnits (b := bicharThree) bicharThree.quadratic) anyons
          (fun i => if i = 0 then 1 else 4) coneOrientation coneFrame (φ ∘ coneRegion) =
        if φ 0 + φ 1 + φ 2 = 0 then 1 else 0 := fun φ => by
    simp only [ribbonScalarDim_anyons, one_zpow, zpow_zero, mul_one, finprod_one, one_mul]
    split_ifs with h
    · exact vertexEdgeFactor_cones_admissible φ h
    · exact vertexEdgeFactor_cones_inadmissible φ h
  rw [shadowStateSum, finsum_eq_sum_of_fintype]
  simp only [e]
  decide +kernel

/-- The orientations of the regions do not matter: however the three discs are oriented, nine
colourings are admissible and the sum is `9`. -/
theorem shadowStateSum_cones_turned (f : Fin 3 → Bool) :
    shadowStateSum (ZMod 7) (autOfUnits (b := bicharThree) bicharThree.quadratic) anyons
      (fun i => if i = 0 then 1 else 4) (turnedOrientation f) coneFrame coneRegion (fun _ => 1)
      (fun _ => 0) = 9 := by
  classical
  have e : ∀ φ : Fin 3 → ZMod 3,
      (∏ᶠ Y : Fin 3, ribbonScalarDim (ZMod 7)
          (autOfUnits (b := bicharThree) bicharThree.quadratic) (anyons (φ Y)) ^ (1 : ℤ) *
          (if φ Y = 0 then (1 : ZMod 7) else 4) ^ (0 : ℤ)) *
        vertexEdgeFactor (ZMod 7) (autOfUnits (b := bicharThree) bicharThree.quadratic) anyons
          (fun i => if i = 0 then 1 else 4) (turnedOrientation f) coneFrame (φ ∘ coneRegion) =
        if turnedSum f φ = 0 then 1 else 0 := fun φ => by
    simp only [ribbonScalarDim_anyons, one_zpow, zpow_zero, mul_one, finprod_one, one_mul]
    split_ifs with h
    · exact vertexEdgeFactor_cones_turned f φ h
    · exact vertexEdgeFactor_cones_turned_zero f φ h
  rw [shadowStateSum, finsum_eq_sum_of_fintype]
  simp only [e]
  clear e
  revert f
  decide +kernel

/-- The leg in the suspension in the triangle of three numbers. -/
def suspensionLeg (i j l : Fin 6) : ZMod 2 × Bool :=
  (if i = 4 ∨ j = 4 ∨ l = 4 then 0 else 1,
    decide (Function.Injective ![i, j, l] ∧ (∃ t ∈ suspensionTriangles,
      Finset.univ.image ![i, j, l] ⊆ t) ∧ suspensionSign ![i, j, l] = 1))

theorem germLeg_suspension (i j l : Fin 6) :
    germLeg suspensionOrientation cycleColour (pt i) (pt j) (pt l) = suspensionLeg i j l := by
  classical
  have e : (![pt i, pt j, pt l] : Fin 3 → Fin 6 →₀ ℝ) = pt ∘ ![i, j, l] := by
    ext m; fin_cases m <;> rfl
  unfold germLeg suspensionLeg cycleColour
  refine Prod.ext ?_ ?_
  · simp [pt_injective.eq_iff, eq_comm]
  · simp only [suspensionOrientation, TriangleModel.orientation, e]
    refine decide_eq_decide.2 ?_
    by_cases h : suspension.IsOrderedFace (pt ∘ ![i, j, l])
    · rw [if_pos h]
      obtain ⟨a, ha, hai, hat⟩ := (isOrderedFace_iff _ _).1 h
      obtain rfl : ![i, j, l] = a := funext fun m => pt_injective (congrFun ha m)
      have e' : idx ∘ pt ∘ ![i, j, l] = ![i, j, l] := funext fun m => idx_pt _
      rw [e']
      exact ⟨fun h => ⟨hai, hat, h⟩, fun h => h.2.2⟩
    · rw [if_neg h]
      exact iff_of_false (by norm_num) fun h' => h ((isOrderedFace_iff _ _).2
        ⟨_, rfl, h'.1, h'.2.1⟩)

/-- The scalar of a cap of fermions. -/
def fermionCap (ℓ : ZMod 2 × Bool) : ZMod 5 :=
  if ℓ.2 ∧ ℓ.1 = 1 then -1 else 1

/-- The factor of the edge from `i` to `j`. -/
def edgeFactor (i j : Fin 6) : ZMod 5 :=
  relistFactor fermionsFive (fun i : ZMod 2 => if i = 0 then (1 : ZMod 5) else 2)
      (fun l => suspensionLeg j i l) (fun m => suspensionSide i j m.rev) (suspensionSide j i) *
    (fermionCap (suspensionLeg i j (suspensionSide i j 0)) *
      fermionCap (suspensionLeg i j (suspensionSide i j 1)) *
      fermionCap (suspensionLeg i j (suspensionSide i j 2)))

/-- A fermion cycle on the suspended tetrahedral graph gives `-1`. -/
theorem vertexEdgeFactor_suspension :
    vertexEdgeFactor (ZMod 5) (autOfUnits (b := flatFive) signTwistFive) fermionsFive
      (fun i => if i = 0 then 1 else 2) suspensionOrientation suspensionFrame cycleColour =
        -1 := by
  classical
  have hfirst : ∀ i j : Fin 6, suspension.IsSingularEdge (pt i) (pt j) ∧
      suspensionFrame.isFirst (pt i) (pt j) ↔
        j ∈ nbrs suspensionTriangles i ∧ suspensionFirst i j = true := by
    intro i j
    simp [singular_suspension, suspensionFrame, TriangleModel.frame]
  have hadm : ∀ e : FirstEnds suspensionFrame, IsAdmissible (fermionsFive)
      (germLeg suspensionOrientation cycleColour e.1.1 e.1.2
        (suspensionFrame.side e.1.1 e.1.2 0))
      (germLeg suspensionOrientation cycleColour e.1.1 e.1.2
        (suspensionFrame.side e.1.1 e.1.2 1))
      (germLeg suspensionOrientation cycleColour e.1.1 e.1.2
        (suspensionFrame.side e.1.1 e.1.2 2)) := by
    rintro ⟨⟨w, x⟩, h⟩
    obtain ⟨i, j, rfl, rfl, -⟩ := (isSingularEdge_iff card_suspensionTriangles w x).1 h.1
    have h' := (hfirst i j).1 h
    simp only [IsAdmissible, suspensionFrame, TriangleModel.frame, idx_pt, germLeg_suspension]
    clear h
    revert h' i j
    decide +kernel
  let u := uniqueStates (k := ZMod 5) fermionsFive hadm
  rw [vertexEdgeFactor, finsum_unique,
    finprod_valence {1, 2, 3, 4} (fun w => (suspension.branches w).ncard = 2) pt pt_injective
      (fun w => ?_),
    finprod_valence {0, 5} (fun w => (suspension.branches w).ncard = 4) pt pt_injective
      (fun w => ?_)]
  rotate_left
  · show (suspension.branches w).ncard = 4 ↔ _
    constructor
    · intro hw
      obtain ⟨i, rfl⟩ := exists_pt_of_branches card_suspensionTriangles (w := w)
        (ne_of_eq_of_ne hw (by norm_num))
      rw [ncard_branches_pt card_suspensionTriangles] at hw
      exact ⟨i, by revert hw i; decide +kernel, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rw [ncard_branches_pt card_suspensionTriangles]
      revert hi i; decide +kernel
  · show (suspension.branches w).ncard = 2 ↔ _
    constructor
    · intro hw
      obtain ⟨i, rfl⟩ := exists_pt_of_branches card_suspensionTriangles (w := w)
        (ne_of_eq_of_ne hw (by norm_num))
      rw [ncard_branches_pt card_suspensionTriangles] at hw
      exact ⟨i, by revert hw i; decide +kernel, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rw [ncard_branches_pt card_suspensionTriangles]
      revert hi i; decide +kernel
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    Fin.reduceEq, or_self, not_false_eq_true, pairValue, multiplicityPairing_eq, quadValue,
    normalisedSixJ_eq]
  generalize (default : EdgeStates (ZMod 5) fermionsFive suspensionOrientation suspensionFrame
    cycleColour) = s
  have hp : ∀ i l, suspensionFrame.pairNumbering (pt i) l = pt (![0, 5] l) := fun i l => by
    simp [suspensionFrame, TriangleModel.frame]
  have hq : ∀ i l, suspensionFrame.quadNumbering (pt i) l = pt (suspensionQuad i l) :=
    fun i l => by simp [suspensionFrame, TriangleModel.frame]
  have hside : ∀ i j l, suspensionFrame.side (pt i) (pt j) l = pt (suspensionSide i j l) :=
    fun i j l => by simp [suspensionFrame, TriangleModel.frame]
  set A : (Fin 6 →₀ ℝ) → (Fin 6 →₀ ℝ) → ZMod 5 := fun w x => scalar (germVector (ZMod 5)
    (autOfUnits (b := flatFive) signTwistFive) fermionsFive
    (fun i => if i = 0 then 1 else 2) suspensionOrientation suspensionFrame cycleColour s w x)
    with hA
  have hcap : ∀ ℓ : ZMod 2 × Bool, capFactor fermionsFive signTwistFive ℓ = fermionCap ℓ := by
    unfold capFactor fermionCap
    decide +kernel
  repeat rw [scalar_recast fermionsFive]
  · simp only [hcap]
    have hfold : ∀ w x, scalar (germVector (ZMod 5)
      (autOfUnits (b := flatFive) signTwistFive) fermionsFive
      (fun i => if i = 0 then 1 else 2) suspensionOrientation suspensionFrame cycleColour s w x)
        = A w x := fun w x => rfl
    simp only [hfold]
    simp only [hp, hq, hside, germLeg_suspension]
    simp only [suspensionQuad, Fin.isValue]
    have key : ∀ i j, suspensionFirst i j = true → j ∈ nbrs suspensionTriangles i →
        A (pt i) (pt j) * A (pt j) (pt i) = edgeFactor i j := by
      intro i j h₁ h₂
      have hf : suspension.IsSingularEdge (pt i) (pt j) ∧
          suspensionFrame.isFirst (pt i) (pt j) := (hfirst i j).2 ⟨h₂, h₁⟩
      have hn : ¬(suspension.IsSingularEdge (pt j) (pt i) ∧
          suspensionFrame.isFirst (pt j) (pt i)) := by
        rw [hfirst]; clear hf; clear * - h₁ h₂; revert h₁ h₂ i j; decide +kernel
      have had := hadm ⟨(pt i, pt j), hf⟩
      simp only [hA]
      rw [scalar_germVector_first fermionsFive _ _ s hf,
        scalar_germVector_second fermionsFive _ _ s hn hf]
      set d := dualGermVector (ZMod 5) (autOfUnits (b := flatFive) signTwistFive)
        fermionsFive (Module.Free.chooseBasis (ZMod 5)
          (germSpace fermionsFive suspensionOrientation suspensionFrame cycleColour (pt i) (pt j)))
        (s ⟨(pt i, pt j), hf⟩) with hd
      have hds : scalar d = _ := scalar_dualGermVector fermionsFive signTwistFive had _ _
      simp only [hcap, hside, germLeg_suspension] at hds
      have h0 := scalar_basis_ne_zero fermionsFive (Module.Free.chooseBasis (ZMod 5)
          (germSpace fermionsFive suspensionOrientation suspensionFrame cycleColour (pt i) (pt j)))
        (s ⟨(pt i, pt j), hf⟩)
      have hr := scalar_relist fermionsFive
        (fun i : ZMod 2 => if i = 0 then (1 : ZMod 5) else 2) pt pt_injective
        (germLeg suspensionOrientation cycleColour (pt j) (pt i))
        (fun l => suspensionLeg j i l) (fun l => germLeg_suspension j i l)
        (fun m => suspensionSide i j m.rev) (suspensionSide j i)
        (by clear * - h₁ h₂; revert h₁ h₂ i j; decide +kernel)
        (p := ![suspensionFrame.side (pt i) (pt j) 2, suspensionFrame.side (pt i) (pt j) 1,
          suspensionFrame.side (pt i) (pt j) 0])
        (q := suspensionFrame.side (pt j) (pt i))
        (by funext m; fin_cases m <;> simp [hside])
        (by funext m; simp [hside]) (recast fermionsFive d)
      rw [hr, scalar_recast fermionsFive
          (by simp only [Matrix.cons_val, hside, germLeg_suspension, negLeg]
              clear * - h₁ h₂; revert h₁ h₂ i j; decide +kernel)
          (by simp only [Matrix.cons_val, hside, germLeg_suspension, negLeg]
              clear * - h₁ h₂; revert h₁ h₂ i j; decide +kernel)
          (by simp only [Matrix.cons_val, hside, germLeg_suspension, negLeg]
              clear * - h₁ h₂; revert h₁ h₂ i j; decide +kernel), hds]
      have hsq : ∀ ℓ, fermionCap ℓ * fermionCap ℓ = 1 := by
        unfold fermionCap
        decide +kernel
      have hinv : ∀ ℓ, (fermionCap ℓ)⁻¹ = fermionCap ℓ := fun ℓ =>
        (eq_inv_of_mul_eq_one_right (hsq ℓ)).symm
      rw [edgeFactor, mul_inv, mul_inv, mul_inv, hinv, hinv, hinv]
      field_simp
    have e : edgeFactor 0 1 * edgeFactor 0 2 * edgeFactor 0 3 * edgeFactor 0 4 *
        edgeFactor 1 5 * edgeFactor 2 5 * edgeFactor 3 5 * edgeFactor 4 5 *
        ((fermionCap (suspensionLeg 1 0 (suspensionSide 1 0 0)) *
          fermionCap (suspensionLeg 1 0 (suspensionSide 1 0 1)) *
          fermionCap (suspensionLeg 1 0 (suspensionSide 1 0 2))) *
        (fermionCap (suspensionLeg 2 0 (suspensionSide 2 0 0)) *
          fermionCap (suspensionLeg 2 0 (suspensionSide 2 0 1)) *
          fermionCap (suspensionLeg 2 0 (suspensionSide 2 0 2))) *
        (fermionCap (suspensionLeg 3 0 (suspensionSide 3 0 0)) *
          fermionCap (suspensionLeg 3 0 (suspensionSide 3 0 1)) *
          fermionCap (suspensionLeg 3 0 (suspensionSide 3 0 2))) *
        (fermionCap (suspensionLeg 4 0 (suspensionSide 4 0 0)) *
          fermionCap (suspensionLeg 4 0 (suspensionSide 4 0 1)) *
          fermionCap (suspensionLeg 4 0 (suspensionSide 4 0 2))) *
        (fermionCap (suspensionLeg 0 1 (suspensionSide 0 1 0)) *
          fermionCap (suspensionLeg 0 1 (suspensionSide 0 1 1)) *
          fermionCap (suspensionLeg 0 1 (suspensionSide 0 1 2)) *
          fermionCap (suspensionLeg 0 2 (suspensionSide 0 2 1)) *
          fermionCap (suspensionLeg 0 2 (suspensionSide 0 2 2)) *
          fermionCap (suspensionLeg 0 3 (suspensionSide 0 3 1))) *
        (fermionCap (suspensionLeg 5 1 (suspensionSide 5 1 0)) *
          fermionCap (suspensionLeg 5 1 (suspensionSide 5 1 1)) *
          fermionCap (suspensionLeg 5 1 (suspensionSide 5 1 2)) *
          fermionCap (suspensionLeg 5 2 (suspensionSide 5 2 1)) *
          fermionCap (suspensionLeg 5 2 (suspensionSide 5 2 2)) *
          fermionCap (suspensionLeg 5 3 (suspensionSide 5 3 1)))) = -1 := by
      decide +kernel
    rw [← e, ← key 0 1 (by decide) (by decide +kernel), ← key 0 2 (by decide) (by decide +kernel),
      ← key 0 3 (by decide) (by decide +kernel), ← key 0 4 (by decide) (by decide +kernel),
      ← key 1 5 (by decide) (by decide +kernel), ← key 2 5 (by decide) (by decide +kernel),
      ← key 3 5 (by decide) (by decide +kernel), ← key 4 5 (by decide) (by decide +kernel)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk, Fin.coe_ofNat_eq_mod,
      Nat.reduceMod, Nat.reduceAdd]
    ring
  all_goals
    simp only [hp, hq, hside, germLeg_suspension, negLeg] <;> decide +kernel

/-- Without singular edges the factor is `1`. -/
theorem vertexEdgeFactor_of_no_singular {k : Type} [Field k] {G : Type} [AddCommGroup G]
    {b : Bicharacter G k} {ι : Type} (V : ι → Pointed b) (θ : 𝟭 (Pointed b) ≅ 𝟭 (Pointed b))
    (r : ι → k) {n : ℕ} {T : SimplicialComplex ℝ (Fin n →₀ ℝ)} (ε : T.RegionOrientation)
    (F : T.GermFrame) (h : ∀ w x, ¬T.IsSingularEdge w x) (col : Finset (Fin n →₀ ℝ) → ι) :
    vertexEdgeFactor k θ V r ε F col = 1 := by
  have : IsEmpty (FirstEnds F) := ⟨fun e => h _ _ e.2.1⟩
  have hb : ∀ w, T.branches w = ∅ := fun w => Set.eq_empty_iff_forall_notMem.2 fun x => h w x
  have h2 : IsEmpty {w // (T.branches w).ncard = 2} := ⟨fun w => by simpa [hb] using w.2⟩
  have h4 : IsEmpty {w // (T.branches w).ncard = 4} := ⟨fun w => by simpa [hb] using w.2⟩
  rw [vertexEdgeFactor, finsum_unique, finprod_of_isEmpty, finprod_of_isEmpty, one_mul]

/-- The complex with no triangle. -/
def noTriangles : Finset (Finset (Fin 1)) := ∅

/-- Its orientation. -/
noncomputable def noOrientation : (complex noTriangles).RegionOrientation :=
  TriangleModel.orientation (Δ := noTriangles) (by decide) (fun _ => 1) (fun _ _ _ => Or.inl rfl)
    (fun _ _ _ h => by simp [noTriangles] at h)
    (fun a b x y _ h => by simpa [noTriangles] using (h a (by simp)).2)

/-- Its frame. -/
noncomputable def noFrame : (complex noTriangles).GermFrame :=
  TriangleModel.frame (Δ := noTriangles) (by decide) (fun _ _ _ => 0) (fun _ _ => true)
    (fun _ _ => 0) (fun _ _ => 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- One region with `χ = 2` and `g = 1`, fermions with the root `2` of `-1`: `1 + 2`. -/
theorem shadowStateSum_surface :
    shadowStateSum (ZMod 5) (autOfUnits (b := flatFive) signTwistFive) fermionsFive
      (fun i => if i = 0 then 1 else 2) noOrientation noFrame (fun _ => ()) (fun _ : Unit => 2)
      (fun _ => 1) = 3 := by
  classical
  have hns : ∀ w x, ¬(complex noTriangles).IsSingularEdge w x := fun w x h => by
    obtain ⟨i, j, -, -, hij, -⟩ := (isSingularEdge_iff (by decide) w x).1 h
    exact hij (Subsingleton.elim _ _)
  rw [shadowStateSum, finsum_eq_sum_of_fintype,
    ← (Equiv.funUnique Unit (ZMod 2)).symm.sum_comp]
  simp only [vertexEdgeFactor_of_no_singular _ _ _ _ _ hns, mul_one,
    finprod_unique,
    Equiv.funUnique_symm_apply, uniqueElim_const, ribbonScalarDim_autOfUnits]
  decide +kernel

/-- A sphere of gleam `1`, `0`, `-1` with the anyons over `ℤ/7`, where `D² = 3`, `Δ = 2` and the
conjugate of `Δ` is `5`: the sums are `5`, `3`, `2`.  Multiplied by `Δ ^ σ * D ^ (-σ - 2)` they are
`D⁻¹`, `1`, `D⁻¹`, the values of `S³`, `S² × S¹`, `S³`; a sum that carried a power of `D` or `Δ`
in it could not give all three. -/
theorem shadowStateSum_sphere_gleams :
    let S := fun g : ℤ => shadowStateSum (ZMod 7)
      (autOfUnits (b := bicharThree) bicharThree.quadratic) anyons
      (fun i => if i = 0 then 1 else 4) noOrientation noFrame (fun _ => ()) (fun _ : Unit => 2)
      (fun _ => g)
    S 2 = 5 ∧ S 0 = 3 ∧ S (-2) = 2 ∧ S 2 * S (-2) = S 0 := by
  classical
  intro S
  have hns : ∀ w x, ¬(complex noTriangles).IsSingularEdge w x := fun w x h => by
    obtain ⟨i, j, -, -, hij, -⟩ := (isSingularEdge_iff (by decide) w x).1 h
    exact hij (Subsingleton.elim _ _)
  have e : ∀ g, S g = ∑ i : ZMod 3, (if i = 0 then (1 : ZMod 7) else 4) ^ g := fun g => by
    show shadowStateSum _ _ _ _ _ _ _ _ _ = _
    rw [shadowStateSum, finsum_eq_sum_of_fintype,
      ← (Equiv.funUnique Unit (ZMod 3)).symm.sum_comp]
    simp only [vertexEdgeFactor_of_no_singular _ _ _ _ _ hns, mul_one, finprod_unique,
      Equiv.funUnique_symm_apply, uniqueElim_const, ribbonScalarDim_anyons, one_zpow, one_mul]
  simp only [e]
  decide +kernel

/-- The empty polyhedron has no state sum. -/
theorem not_isShadowStateSum_empty {k : Type} [Field k] {C : Type} [Category.{0} C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]
    {ι : Type} (θ : 𝟭 C ≅ 𝟭 C) (V : ι → C) (r : ι → k) {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [DecidableEq F] {W : SimplicialComplex ℝ F} (oW : W.Orientation 4) (z : k) :
    ¬IsShadowStateSum k θ V r oW ∅ z := by
  rintro ⟨-, -, -, -, -, T, ε, Fr, L, g, region, -⟩
  obtain ⟨D, x, hx, -⟩ := region ∅
  exact hx.1


/-- Without singular edges the factor is `1`, on any complex and in any category. -/
theorem vertexEdgeFactor_surface {k : Type} [Field k] {C : Type*} [Category* C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]
    {ι : Type*} (V : ι → C) (θ : 𝟭 C ≅ 𝟭 C) (r : ι → k) {E : Type} [AddCommGroup E]
    [Module ℝ E] [DecidableEq E]
    {T : SimplicialComplex ℝ E} (ε : T.RegionOrientation)
    (F : T.GermFrame) (h : ∀ w x, ¬T.IsSingularEdge w x) (col : Finset E → ι) :
    vertexEdgeFactor k θ V r ε F col = 1 := by
  have : IsEmpty (FirstEnds F) := ⟨fun e => h _ _ e.2.1⟩
  have hb : ∀ w, T.branches w = ∅ := fun w => Set.eq_empty_iff_forall_notMem.2 fun x => h w x
  have h2 : IsEmpty {w // (T.branches w).ncard = 2} := ⟨fun w => by simpa [hb] using w.2⟩
  have h4 : IsEmpty {w // (T.branches w).ncard = 4} := ⟨fun w => by simpa [hb] using w.2⟩
  rw [vertexEdgeFactor, finsum_unique, finprod_of_isEmpty, finprod_of_isEmpty, one_mul]

/-- A sphere of gleam one carries the whole twist: with the anyons over `ℤ/7` the sum is
`1 + v + v = 5` for their twist `v = 2`, and for the opposite gleam it is `2`. -/
theorem shadowStateSum_sphere_gleam_one (g : ℤ) (hg : IsHalfTurnCount 1 g) :
    shadowStateSum (ZMod 7) (autOfUnits (b := bicharThree) bicharThree.quadratic) anyons
      (fun i => if i = 0 then 1 else 4) noOrientation noFrame (fun _ => ()) (fun _ : Unit => 2)
      (fun _ => g) = 5 := by
  obtain rfl : g = 2 := by
    simp only [IsHalfTurnCount, mul_one] at hg
    exact_mod_cast hg
  exact shadowStateSum_sphere_gleams.1

/-- A closed region of gleam `0` in quantum `sl₂` at `exp (2πi/16)`, whose simple objects have the
dimensions `1, √2, 1`: the sum is `D² = 1 + 2 + 1`, as `dim ^ χ` with `χ = 2` gives and
`dim ^ (-χ)` would not. -/
theorem shadowStateSum_surface_quantumSl2 (s : ℂˣ)
    (hs : (s : ℂ) = Complex.exp (2 * Real.pi * Complex.I / 16))
    (r : SimpleClass (QuantumSl2.FundamentalQuotient s) → ℂ) :
    shadowStateSum ℂ (QuantumSl2.FundamentalQuotient.twist s)
      (SimpleClass.out (C := QuantumSl2.FundamentalQuotient s)) r noOrientation noFrame
      (fun _ => ()) (fun _ : Unit => 2) (fun _ => 0) = 4 := by
  have hns : ∀ w x, ¬(complex noTriangles).IsSingularEdge w x := fun w x h => by
    obtain ⟨i, j, -, -, hij, -⟩ := (isSingularEdge_iff (by decide) w x).1 h
    exact hij (Subsingleton.elim _ _)
  rw [shadowStateSum, ← finsum_comp_equiv (Equiv.funUnique Unit _).symm]
  simp only [vertexEdgeFactor_surface _ _ _ _ _ hns, mul_one, finprod_unique,
    Equiv.funUnique_symm_apply, uniqueElim_const, zpow_zero]
  rw [CraneYetter.tetrahedron.finsum_comp_ribbonScalarDim_quantumSl2_complex hs
    (fun a => ⟨Iso.refl _⟩) (fun x => x ^ (2 : ℤ)), one_zpow, zpow_ofNat,
    CraneYetter.tetrahedron.ofReal_sqrt_two_sq]
  norm_num

/-- On a polyhedron without singular points neither the triangulation, nor the orientations of
its regions, nor the frame, nor the regions of the triangles matter. -/
theorem shadowStateSum_eq_of_surface {k : Type} [Field k] {C : Type*} [Category* C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]
    {ι : Type*} (V : ι → C) (θ : 𝟭 C ≅ 𝟭 C) (r : ι → k) {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [DecidableEq F] {X : Set F} (hX : discPoints X = X)
    {T T' : SimplicialComplex ℝ F} (hT : T.space = X) (hT' : T'.space = X)
    (ε : T.RegionOrientation) (ε' : T'.RegionOrientation) (G : T.GermFrame) (G' : T'.GermFrame)
    {R : Type*} (region region' : Finset F → R) (χ g : R → ℤ) :
    shadowStateSum k θ V r ε G region χ g = shadowStateSum k θ V r ε' G' region' χ g := by
  have h := FurtherTheory.not_isSingularEdge_of_discPoints_eq (T := T) (by rw [hT]; exact hX)
  have h' := FurtherTheory.not_isSingularEdge_of_discPoints_eq (T := T') (by rw [hT']; exact hX)
  simp only [shadowStateSum, vertexEdgeFactor_surface _ _ _ _ _ h,
    vertexEdgeFactor_surface _ _ _ _ _ h']

/-- So a state sum of a polyhedron without singular points depends on its line fields alone:
whatever triangulates it, and however, the same number comes out. -/
theorem isShadowStateSum_surface_choices {k : Type} [Field k] {C : Type*} [Category* C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]
    {ι : Type*} (V : ι → C) (θ : 𝟭 C ≅ 𝟭 C) (r : ι → k) {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [DecidableEq F] {W : SimplicialComplex ℝ F} {ω : W.Orientation 4}
    {X : Set F} (hX : discPoints X = X) {z : k} (h : IsShadowStateSum k θ V r ω X z) :
    ∃ (L : ∀ Y : Regions X, RegionLineField ω X Y.1) (g : Regions X → ℤ),
      (∀ Y, IsHalfTurnCount (L Y).gleam (g Y)) ∧
        ∀ (T : SimplicialComplex ℝ F) (ε : T.RegionOrientation) (G : T.GermFrame)
          (region : Finset F → Regions X), T.space = X →
            z = shadowStateSum k θ V r ε G region (fun Y => (L Y).surface.eulerChar) g := by
  obtain ⟨-, -, -, -, -, T₀, ε₀, G₀, L, g, region₀, -, hT₀, -, hg, rfl⟩ := h
  exact ⟨L, g, hg, fun T ε G region hT =>
    shadowStateSum_eq_of_surface V θ r hX hT₀ hT ε₀ ε G₀ G region₀ region _ g⟩

/-- A polyhedron with a sum over colourings is compact: its triangulation is finite. -/
theorem isCompact_of_hasRegionSum {k : Type} [Field k] {C : Type*} [Category* C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]
    {ι : Type*} {V : ι → C} {θ : 𝟭 C ≅ 𝟭 C} {r : ι → k} {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [DecidableEq F] {W : SimplicialComplex ℝ F} {ω : W.Orientation 4}
    {X : Set F} {z : k} (h : HasRegionSum k θ V r ω X z) : IsCompact X := by
  obtain ⟨T, -, -, -, -, -, hT, rfl, -⟩ := h
  exact isCompact_space_of_finite_faces hT

open CoordinateSurface in
theorem eulerChar_realised (P : PreAbstractSimplicialComplex (Fin 4))
    (S : Finset (Finset (Fin 4))) (hS : ∀ u, u ∈ P.faces ↔ u ∈ S) :
    (realised P).eulerChar = ∑ u ∈ S, (-1 : ℤ) ^ (u.card + 1) := by
  classical
  have h : (realised P).faces = ↑(S.image fun u => u.image basis) := by
    ext s
    simp [CoordinateSurface.mem_faces_iff, hS]
  rw [eulerChar, finsum_subtype_eq_finsum_cond (f := fun s : Finset (Fin 4 → ℝ) =>
      (-1 : ℤ) ^ (s.card + 1)) (fun s => s ∈ (realised P).faces),
    finsum_cond_eq_sum_of_cond_iff (t := (S.image fun u => u.image basis)) _
      (fun {s} _ => by rw [h]; exact Finset.mem_coe),
    Finset.sum_image fun a _ c _ h => Finset.image_injective basis_injective h]
  exact Finset.sum_congr rfl fun u _ => by
    rw [Finset.card_image_of_injective _ basis_injective]

open CoordinateSurface in
/-- The boundary of the tetrahedron in four-space has Euler characteristic `2`. -/
theorem eulerChar_tetraSurface : (realised tetraFaces).eulerChar = 2 := by
  rw [eulerChar_realised tetraFaces
    (Finset.univ.filter fun u => u.Nonempty ∧ u ≠ Finset.univ) fun u => by
      simp [mem_tetraFaces]]
  decide

open CoordinateSurface in
/-- The centre of a triangle of a realised complex. -/
theorem barycentre_mem {P : PreAbstractSimplicialComplex (Fin 4)} {t : Finset (Fin 4 → ℝ)}
    (ht : t ∈ (realised P).faces) (h3 : t.card = 3) :
    (3 : ℝ)⁻¹ • ∑ y ∈ t, y ∈ (realised P).space :=
  (realised P).convexHull_subset_space ht (by
    rw [Finset.smul_sum]
    exact (convex_convexHull ℝ _).sum_mem (fun _ _ => by norm_num)
      (by rw [Finset.sum_const, h3]; norm_num)
      fun y hy => subset_convexHull ℝ _ (Finset.mem_coe.2 hy))

open CoordinateSurface TetrahedralSphere in
/-- The sphere in the box, with any orientation of the box, has the sum over the colours of the
squares of the dimensions, in any category. -/
theorem hasRegionSum_sphere_dims {k : Type} [Field k] {C : Type*} [Category* C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]
    {ι : Type*} [Fintype ι] (θ : 𝟭 C ≅ 𝟭 C) (V : ι → C) (r : ι → k)
    (W : SimplicialComplex ℝ (Fin 4 → ℝ)) (hW : W.space = box) (ω : W.Orientation 4) :
    HasRegionSum k θ V r ω sphere.space (∑ i, ribbonScalarDim k θ (V i) ^ (2 : ℤ)) := by
  classical
  have hY : ∀ Y : Regions sphere.space, Y.1 = sphere.space := fun Y => by
    obtain ⟨x, hx, h⟩ := Y.2
    rw [h, regionAt_sphere hx]
  have hne : basis 0 ∈ discPoints sphere.space := by
    rw [discPoints_sphere, sphere, mem_space_tetra]
    exact ⟨fun i => by simp [basis, Pi.single_apply]; split_ifs <;> norm_num, by simp [basis],
      1, by simp [basis]⟩
  let Y₀ : Regions sphere.space := ⟨sphere.space, basis 0, hne, (regionAt_sphere hne).symm⟩
  let u : Unique (Regions sphere.space) :=
    { default := Y₀, uniq := fun Y => Subtype.ext (hY Y) }
  let L : ∀ Y : Regions sphere.space, RegionLineField ω sphere.space Y.1 := fun Y =>
    (hY Y).symm ▸ lineField W hW ω
  have hL : ∀ Y, (L Y).gleam = 0 ∧ (L Y).surface.eulerChar = 2 := fun Y => by
    obtain rfl : Y = Y₀ := u.uniq Y
    refine ⟨gleam_lineField W hW ω, ?_⟩
    exact eulerChar_tetraSurface
  refine ⟨realised tetraFaces, regionOrientation _, CoordinateSurface.frame _,
    L, fun _ => 0, fun _ => Y₀,
    CoordinateSurface.finite_faces _, rfl, fun s hs h3 => ?_,
    fun Y => by simp [IsHalfTurnCount, (hL Y).1], ?_⟩
  · exact (regionAt_sphere (discPoints_sphere.ge (barycentre_mem hs h3))).symm
  · simp only [shadowStateSum, vertexEdgeFactor_surface _ _ _ _ _
      (CoordinateSurface.not_isSingularEdge _),
      mul_one,
      finprod_unique, zpow_zero, (hL _).2]
    rw [finsum_eq_sum_of_fintype, ← (Equiv.funUnique (Regions sphere.space) ι).symm.sum_comp]
    simp

open CoordinateSurface TetrahedralSphere in
/-- For a pointed category the dimensions are the twists times the self-braidings. -/
theorem hasRegionSum_sphere {k : Type} [Field k] {G : Type} [AddCommGroup G] [Fintype G]
    {b : Bicharacter G k} (t : G → kˣ) (r : G → k) (W : SimplicialComplex ℝ (Fin 4 → ℝ))
    (hW : W.space = box) (ω : W.Orientation 4) :
    HasRegionSum k (autOfUnits (b := b) t) (fun g => (⟨g⟩ : Pointed b)) r ω sphere.space
      (∑ g : G, ((t g : k) * b.toFun g (-g)) ^ (2 : ℤ)) := by
  simpa [ribbonScalarDim_autOfUnits] using
    hasRegionSum_sphere_dims (autOfUnits (b := b) t) (fun g => (⟨g⟩ : Pointed b)) r W hW ω

/-- All objects of a pointed category of a finite group, one in each degree, are a colour family. -/
theorem isColourFamily_pointed {k : Type} [Field k] {G : Type} [AddCommGroup G] [Finite G]
    {b : Bicharacter G k} : IsColourFamily (fun g => (⟨g⟩ : Pointed b)) := by
  refine ⟨inferInstance, fun _ => inferInstance, fun S _ => ⟨S.deg, ⟨Iso.refl _⟩, ?_⟩⟩
  rintro g ⟨e⟩
  exact (deg_eq_of_iso e).symm

/-- Colours are finitely many: a pointed category of an infinite group has no colour family. -/
theorem not_isColourFamily_of_infinite {k : Type} [Field k] {G : Type} [AddCommGroup G]
    [Infinite G] {b : Bicharacter G k} {ι : Type*} (V : ι → Pointed b) : ¬IsColourFamily V := by
  intro h
  have := h.1
  choose f hf using fun g : G => (h.2.2 (⟨g⟩ : Pointed b) inferInstance).exists
  refine not_injective_infinite_finite f fun g g' hg => ?_
  obtain ⟨⟨e⟩, ⟨e'⟩⟩ := And.intro (hf g) (hf g')
  exact deg_eq_of_iso (e ≪≫ eqToIso (congrArg V hg) ≪≫ e'.symm)

/-- The unit alone is no colour family for the fermions, nor is a colour listed twice. -/
theorem not_isColourFamily_fermions :
    ¬IsColourFamily (fun _ : Unit => fermionsFive 0) ∧
      ¬IsColourFamily (fun _ : Fin 2 => fermionsFive 0) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨u, ⟨e⟩, -⟩ := h.2.2 (fermionsFive 1) inferInstance
    exact absurd (deg_eq_of_iso e) (by decide : ¬(1 : ZMod 2) = 0)
  · obtain ⟨i, hi, hu⟩ := h.2.2 (fermionsFive 0) inferInstance
    exact absurd ((hu 0 ⟨Iso.refl _⟩).trans (hu 1 ⟨Iso.refl _⟩).symm) (by decide)

/-- Colours are simple: a line and the zero space are no colour family of the rational vector
spaces. -/
theorem not_isColourFamily_zero : ¬IsColourFamily fun b : Bool =>
    bif b then ModuleCat.of ℚ ℚ else ModuleCat.of ℚ PUnit := fun h =>
  have : Simple (ModuleCat.of ℚ PUnit.{1}) := h.2.1 false
  have := isSimpleModule_of_simple (ModuleCat.of ℚ PUnit.{1})
  not_nontrivial PUnit.{1} (IsSimpleModule.nontrivial ℚ (ModuleCat.of ℚ PUnit.{1}))

/-- Without all simple objects as colours there is no state sum. -/
theorem not_isShadowStateSum_one_colour {W : SimplicialComplex ℝ (Fin 4 → ℝ)}
    (ω : W.Orientation 4) (X : Set (Fin 4 → ℝ)) (z : ZMod 5) :
    ¬IsShadowStateSum (ZMod 5) (autOfUnits (b := flatFive) signTwistFive)
      (fun _ : Unit => fermionsFive 0) (fun _ => 1) ω X z := fun h =>
  not_isColourFamily_fermions.1 h.1

/-- The anyons with the roots `1, 4, 4` satisfy the conditions on the category. -/
theorem anyons_conditions :
    IsRibbon (autOfUnits (b := bicharThree) bicharThree.quadratic) ∧
      (∀ i, (fun i : ZMod 3 => if i = 0 then (1 : ZMod 7) else 4) i ^ 2 =
        twistScalar (ZMod 7) (autOfUnits (b := bicharThree) bicharThree.quadratic) (anyons i)) ∧
      ∀ i j, Nonempty (anyons j ≅ ((anyons i)ᘁ : Pointed bicharThree)) →
        (fun i : ZMod 3 => if i = 0 then (1 : ZMod 7) else 4) j =
          (fun i : ZMod 3 => if i = 0 then (1 : ZMod 7) else 4) i := by
  refine ⟨isRibbon_quadraticTwist bicharThree, fun i => ?_, ?_⟩
  · rw [twistScalar_autOfUnits]
    revert i
    decide +kernel
  · rintro i j ⟨e⟩
    obtain rfl : j = -i := deg_eq_of_iso e
    clear e
    revert i
    decide +kernel

/-- The fermions with the root `2` of `-1` satisfy the conditions on the category. -/
theorem fermions_conditions :
    IsRibbon (autOfUnits (b := flatFive) signTwistFive) ∧
      (∀ i, (fun i : ZMod 2 => if i = 0 then (1 : ZMod 5) else 2) i ^ 2 =
        twistScalar (ZMod 5) (autOfUnits (b := flatFive) signTwistFive) (fermionsFive i)) ∧
      ∀ i j, Nonempty (fermionsFive j ≅ ((fermionsFive i)ᘁ : Pointed flatFive)) →
        (fun i : ZMod 2 => if i = 0 then (1 : ZMod 5) else 2) j =
          (fun i : ZMod 2 => if i = 0 then (1 : ZMod 5) else 2) i := by
  refine ⟨(isRibbon_autOfUnits_iff _).2 ⟨(isTwist_autOfUnits_iff _).2 (by decide +kernel),
    by decide +kernel⟩, fun i => ?_, ?_⟩
  · rw [twistScalar_autOfUnits]
    revert i
    decide +kernel
  · rintro i j ⟨e⟩
    obtain rfl : j = -i := deg_eq_of_iso e
    clear e
    revert i
    decide +kernel

/-- A wrong sign of the root is still a root, and a wrong root is none: the fermion with root `1`
has no state sum, whatever the polyhedron. -/
theorem not_isShadowStateSum_wrong_root {W : SimplicialComplex ℝ (Fin 4 → ℝ)}
    (ω : W.Orientation 4) (X : Set (Fin 4 → ℝ)) (z : ZMod 5) :
    ¬IsShadowStateSum (ZMod 5) (autOfUnits (b := flatFive) signTwistFive) fermionsFive
      (fun _ => 1) ω X z := fun h => by
  have h1 := h.2.2.1 1
  rw [twistScalar_autOfUnits] at h1
  revert h1
  decide +kernel

/-- Roots that differ on dual colours give no state sum: `4` and `3` both square to the twist `2`
of the two anyons that are dual to each other. -/
theorem not_isShadowStateSum_unequal_dual_roots {W : SimplicialComplex ℝ (Fin 4 → ℝ)}
    (ω : W.Orientation 4) (X : Set (Fin 4 → ℝ)) (z : ZMod 7) :
    ¬IsShadowStateSum (ZMod 7) (autOfUnits (b := bicharThree) bicharThree.quadratic) anyons
      (fun i => if i = 0 then 1 else if i = 1 then 4 else 3) ω X z := fun h => by
  have h1 := h.2.2.2.1 1 2 ⟨eqToIso (congrArg anyons (by decide : (2 : ZMod 3) = -1))⟩
  revert h1
  decide +kernel

/-- A twist that is not balanced gives no state sum. -/
theorem not_isShadowStateSum_not_ribbon {W : SimplicialComplex ℝ (Fin 4 → ℝ)}
    (ω : W.Orientation 4) (X : Set (Fin 4 → ℝ)) (z : ZMod 5) :
    ¬IsShadowStateSum (ZMod 5) (autOfUnits (b := flatFive) fun g => if g = 0 then -1 else 1)
      fermionsFive (fun i => if i = 0 then 2 else 1) ω X z := fun h => by
  have h1 := (isTwist_autOfUnits_iff _).1 h.2.1.1 0 0
  revert h1
  decide +kernel

/-- The sphere with a point outside the box is not flat in it, so it has no state sum there. -/
theorem not_isShadowStateSum_farPoint (W : SimplicialComplex ℝ (Fin 4 → ℝ))
    (hW : W.space = TetrahedralSphere.box) (ω : W.Orientation 4) (z : ZMod 7) :
    ¬IsShadowStateSum (ZMod 7) (autOfUnits (b := bicharThree) bicharThree.quadratic) anyons
      (fun i => if i = 0 then 1 else 4) ω
      (TetrahedralSphere.sphere.space ∪ {fun _ => 5}) z := fun h => by
  obtain ⟨g, m, -, -, h0, hsub, -⟩ := h.2.2.2.2.1.2 (fun _ => 5) (Or.inr rfl)
  have h5 : (fun _ : Fin 4 => (5 : ℝ)) ∈ TetrahedralSphere.box :=
    hW ▸ hsub ⟨0, ⟨fun _ => by simp, fun _ => by simp⟩, h0⟩
  have := h5.2 0
  norm_num at this

/-- The sphere is a shadow of its kind: flat, with the anyons over `ℤ/7` its sum is `3`. -/
theorem exists_isShadowStateSum_sphere :
    ∃ (W : SimplicialComplex ℝ (Fin 4 → ℝ)) (X : Set (Fin 4 → ℝ)),
      IsFlatSimpleSubpolyhedron X W.space ∧ ∀ ω : W.Orientation 4,
        IsShadowStateSum (ZMod 7) (autOfUnits (b := bicharThree) bicharThree.quadratic) anyons
          (fun i => if i = 0 then 1 else 4) ω X 3 := by
  obtain ⟨W, hW⟩ := TetrahedralSphere.exists_space_eq_box
  refine ⟨W, _, hW.symm ▸ TetrahedralSphere.isFlat, fun ω => ?_⟩
  have h := hasRegionSum_sphere (b := bicharThree) bicharThree.quadratic
    (fun i : ZMod 3 => if i = 0 then 1 else 4) W hW ω
  have e : (∑ g : ZMod 3, ((bicharThree.quadratic g : ZMod 7) * bicharThree.toFun g (-g)) ^
      (2 : ℤ)) = 3 := by
    simp only [← Units.val_mul, Bicharacter.quadratic_mul_neg, Units.val_one, one_zpow]
    decide
  rw [← e]
  exact ⟨isColourFamily_pointed, anyons_conditions.1, anyons_conditions.2.1, anyons_conditions.2.2,
    hW.symm ▸ TetrahedralSphere.isFlat, h⟩

/-- With fermions, of dimensions `1` and `-1`, the sum of the sphere is `2`. -/
theorem isShadowStateSum_sphere_fermions (W : SimplicialComplex ℝ (Fin 4 → ℝ))
    (hW : W.space = TetrahedralSphere.box) (ω : W.Orientation 4) :
    IsShadowStateSum (ZMod 5) (autOfUnits (b := flatFive) signTwistFive) fermionsFive
      (fun i => if i = 0 then 1 else 2) ω TetrahedralSphere.sphere.space 2 := by
  have h := hasRegionSum_sphere (b := flatFive) signTwistFive
    (fun i : ZMod 2 => if i = 0 then 1 else 2) W hW ω
  have e : (∑ g : ZMod 2, ((signTwistFive g : ZMod 5) * flatFive.toFun g (-g)) ^ (2 : ℤ)) = 2 := by
    simp only [zpow_two]
    decide
  rw [← e]
  exact ⟨isColourFamily_pointed, fermions_conditions.1, fermions_conditions.2.1,
    fermions_conditions.2.2,
    hW.symm ▸ TetrahedralSphere.isFlat, h⟩

open QuantumSl2 QuantumSl2.FundamentalQuotient in
/-- The sphere is a shadow for the category of the Reshetikhin–Turaev invariants: with quantum
`sl₂` at `exp (2πi/16)` and square roots of its twists it has the sum `D² = 4`. -/
theorem exists_isShadowStateSum_sphere_quantumSl2 :
    ∃ (s : ℂˣ) (W : SimplicialComplex ℝ (Fin 4 → ℝ)) (X : Set (Fin 4 → ℝ))
      (r : SimpleClass (FundamentalQuotient s) → ℂ),
      (s : ℂ) = Complex.exp (2 * Real.pi * Complex.I / 16) ∧ ∀ ω : W.Orientation 4,
      IsShadowStateSum ℂ (twist s) (SimpleClass.out (C := FundamentalQuotient s)) r ω X 4 := by
  classical
  let s := CraneYetter.tetrahedron.sixteenthRoot
  have hs : (s : ℂ) = Complex.exp (2 * Real.pi * Complex.I / 16) := rfl
  have h4 := isPrimitiveRoot_pow_four_of_eq_exp_sixteenth hs
  have hF := isFusion (by decide : 2 ≤ 4) h4
  have hfin : IsFiniteAbelian ℂ (FundamentalQuotient s) := inferInstance
  have := SimpleClass.finite_of_isFiniteAbelian ℂ (FundamentalQuotient s)
  let := Fintype.ofFinite (SimpleClass (FundamentalQuotient s))
  have hθ := isRibbon_twist (by decide : 2 ≤ 4) h4
  choose f hf using fun x : ℂ => IsAlgClosed.exists_pow_nat_eq x zero_lt_two
  obtain ⟨W, hW⟩ := TetrahedralSphere.exists_space_eq_box
  refine ⟨s, W, TetrahedralSphere.sphere.space,
    fun a => f (twistScalar ℂ (twist s) a.out), hs, fun ω => ?_⟩
  have e : (∑ a : SimpleClass (FundamentalQuotient s),
      ribbonScalarDim ℂ (twist s) a.out ^ (2 : ℤ)) = 4 := by
    rw [← finsum_eq_sum_of_fintype,
      CraneYetter.tetrahedron.finsum_comp_ribbonScalarDim_quantumSl2_complex hs
      (fun a => ⟨Iso.refl _⟩) (fun x => x ^ (2 : ℤ)), one_zpow, zpow_ofNat,
      CraneYetter.tetrahedron.ofReal_sqrt_two_sq]
    norm_num
  rw [← e]
  refine ⟨⟨inferInstance, fun _ => inferInstance, fun S hS => ?_⟩, hθ, fun a => hf _, ?_,
    hW.symm ▸ TetrahedralSphere.isFlat, hasRegionSum_sphere_dims _ _ _ W hW ω⟩
  · obtain ⟨i⟩ := SimpleClass.nonempty_out_mk_iso S
    exact ⟨SimpleClass.mk S, ⟨i.symm⟩, fun b ⟨j⟩ =>
      SimpleClass.eq_of_nonempty_out_iso ⟨j.symm ≪≫ i.symm⟩⟩
  · rintro a b ⟨j⟩
    show f _ = f _
    rw [twistScalar_eq_of_iso ℂ (twist s) j, hθ.twistScalar_rightDual ℂ
      (bijective_algebraMap_end_of_simple (by decide : 2 ≤ 4) h4 a.out)]

open CoordinateSurface in
/-- With the trivial twist on `ℤ/2` the sum of the sphere is `2` whatever triangulation,
orientation, frame and line field compute it: it is the only state sum, and every other value is
none. -/
theorem isShadowStateSum_sphere_trivial_iff (W : SimplicialComplex ℝ (Fin 4 → ℝ))
    (hW : W.space = TetrahedralSphere.box) (ω : W.Orientation 4) (z : ZMod 5) :
    IsShadowStateSum (ZMod 5) (autOfUnits (b := flatFive) fun _ => 1) fermionsFive
      (fun _ => 1) ω TetrahedralSphere.sphere.space z ↔ z = 2 := by
  classical
  have hd : ∀ i : ZMod 2, ribbonScalarDim (ZMod 5) (autOfUnits (b := flatFive) fun _ => 1)
      (fermionsFive i) = 1 := fun i => by
    rw [ribbonScalarDim_autOfUnits]
    revert i
    decide +kernel
  constructor
  · rintro ⟨-, -, -, -, -, T, ε, F, L, g, region, -, hT, -, -, rfl⟩
    have hns := FurtherTheory.not_isSingularEdge_of_discPoints_eq (T := T)
      (by rw [hT]; exact TetrahedralSphere.discPoints_sphere)
    have hne : basis 0 ∈ discPoints TetrahedralSphere.sphere.space := by
      rw [TetrahedralSphere.discPoints_sphere, TetrahedralSphere.sphere, mem_space_tetra]
      exact ⟨fun i => by simp [basis, Pi.single_apply]; split_ifs <;> norm_num, by simp [basis],
        1, by simp [basis]⟩
    let u : Unique (Regions TetrahedralSphere.sphere.space) :=
      { default := ⟨_, basis 0, hne, (TetrahedralSphere.regionAt_sphere hne).symm⟩
        uniq := fun Y => Subtype.ext (by
          obtain ⟨x, hx, h⟩ := Y.2
          exact h.trans (TetrahedralSphere.regionAt_sphere hx)) }
    simp only [shadowStateSum, vertexEdgeFactor_surface _ _ _ _ _ hns, mul_one, finprod_unique,
      hd, one_zpow]
    rw [finsum_eq_sum_of_fintype,
      ← (Equiv.funUnique (Regions TetrahedralSphere.sphere.space) (ZMod 2)).symm.sum_comp]
    decide +kernel
  · rintro rfl
    have e : (∑ g : ZMod 2, (((fun _ => 1 : ZMod 2 → (ZMod 5)ˣ) g : ZMod 5) *
        flatFive.toFun g (-g)) ^ (2 : ℤ)) = 2 := by
      simp only [zpow_two]
      decide
    rw [← e]
    refine ⟨isColourFamily_pointed, (isRibbon_autOfUnits_iff _).2
      ⟨(isTwist_autOfUnits_iff _).2 (by decide +kernel), by decide +kernel⟩, fun i => ?_,
      fun _ _ _ => rfl, hW.symm ▸ TetrahedralSphere.isFlat,
      hasRegionSum_sphere (b := flatFive) _ (fun _ : ZMod 2 => 1) W hW ω⟩
    rw [twistScalar_autOfUnits]
    revert i
    decide +kernel

open CoordinateSurface in
/-- With the trivial twist on super lines, of dimensions `1` and `-1`, the sphere has the sum `2`:
a closed region counts with its Euler characteristic `2`, where a disc would give `1 + (-1) = 0`. -/
theorem isShadowStateSum_sphere_super (W : SimplicialComplex ℝ (Fin 4 → ℝ))
    (hW : W.space = TetrahedralSphere.box) (ω : W.Orientation 4) :
    IsShadowStateSum (ZMod 5) (autOfUnits (b := superBicharacter (ZMod 5)) fun _ => 1)
      (fun g : ZMod 2 => (⟨g⟩ : Pointed (superBicharacter (ZMod 5)))) (fun _ => 1) ω
      TetrahedralSphere.sphere.space 2 := by
  have h := hasRegionSum_sphere (b := superBicharacter (ZMod 5)) (fun _ => 1)
    (fun _ : ZMod 2 => 1) W hW ω
  have e : (∑ g : ZMod 2, (((fun _ => 1 : ZMod 2 → (ZMod 5)ˣ) g : ZMod 5) *
      (superBicharacter (ZMod 5)).toFun g (-g)) ^ (2 : ℤ)) = 2 := by
    simp only [zpow_two]
    decide +kernel
  rw [← e]
  refine ⟨isColourFamily_pointed, (isRibbon_autOfUnits_iff _).2
    ⟨(isTwist_autOfUnits_iff _).2 (by decide +kernel), by decide +kernel⟩, fun i => ?_,
    fun _ _ _ => rfl, hW.symm ▸ TetrahedralSphere.isFlat, h⟩
  rw [twistScalar_autOfUnits]
  revert i
  decide +kernel

/-- A gleam of one half is one half turn and a gleam of one is two, so `r` enters there as
`r ^ 2 = v`. -/
theorem isHalfTurnCount_values :
    IsHalfTurnCount (1 / 2) 1 ∧ IsHalfTurnCount 1 2 ∧ ¬IsHalfTurnCount 1 1 := by
  simp [IsHalfTurnCount]

section Choices

open FurtherTheory.ShadowFrames

variable {k : Type} [Field k] {C : Type} [Category.{0} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {ι : Type} {θ : 𝟭 C ≅ 𝟭 C} {V : ι → C} {r : ι → k}

/-- Relisting is an action: through a middle listing or at once, the vector is the same. -/
theorem relist_relist_listings (hθ : IsRibbon θ)
    (h : ∀ i, θ.hom.app (V i) = r i ^ 2 • 𝟙 (V i)) (hr : ∀ i, r i ≠ 0) {E : Type} [DecidableEq E]
    (leg : E → ι × Bool) {p q s : Fin 3 → E} (hp : Function.Injective p)
    (hq : Function.Injective q) (hs : Function.Injective s) (hpq : ∀ i, q i ∈ Set.range p)
    (hqs : ∀ i, s i ∈ Set.range q)
    (f : multiplicitySpace V (leg (p 0)) (leg (p 1)) (leg (p 2))) :
    relist k V r leg q s (relist k V r leg p q f) = relist k V r leg p s f :=
  relist_relist hθ h hr leg hp hq hs hpq hqs f

/-- In a fusion category the chosen dual vectors pair with the basis as the identity matrix. -/
theorem multiplicityPairing_dualGermVector [IsFusion k C] (θ : 𝟭 C ≅ 𝟭 C) {x y z : ι × Bool}
    {κ : Type} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ k (multiplicitySpace V x y z)) (i j : κ) :
    multiplicityPairing k θ V (b j) (dualGermVector k θ V b i) = if j = i then 1 else 0 := by
  obtain ⟨b', -, hb'⟩ := Shadow.exists_dual_multiplicityPairing V k θ b
  rw [dualGermVector_eq V k θ b i (hb' i)]
  exact (hb' i (b' i)).2 rfl j

variable [IsFusion k C] {E : Type} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} (ε : T.RegionOrientation)

/-- The bases do not matter: any dual families at the edges give the vertex-and-edge factor. -/
theorem vertexEdgeFactor_eq_dual_families (F : T.GermFrame) (col : Finset E → ι)
    [Fintype (FirstEnds F)] [Fintype (Nodes T)]
    (hval : ∀ w x, T.IsSingularEdge w x → (T.branches w).ncard = 2 ∨ (T.branches w).ncard = 4)
    {κ : FirstEnds F → Type} [∀ e, Fintype (κ e)]
    (b : ∀ e, κ e → firstSpace V ε F col e) (b' : ∀ e, κ e → secondSpace V ε F col e)
    (hb : ∀ e, TensorNetwork.IsDualPair (edgeForm k θ V ε F col e) (b e) (b' e)) :
    vertexEdgeFactor k θ V r ε F col =
      ∑ p : ∀ e, κ e, ∏ n, nodeValue k θ V ε F col
        (germVectorOf k V r ε F col (fun e => b e (p e)) fun e => b' e (p e)) n :=
  vertexEdgeFactor_eq_sum hval b b' hb

/-- The bases and their dual vectors do not matter for the state sum: any dual families at the
edges, chosen anew for every colouring, give it. -/
theorem shadowStateSum_eq_dual_families (F : T.GermFrame) [Fintype (FirstEnds F)]
    [Fintype (Nodes T)]
    (hval : ∀ w x, T.IsSingularEdge w x → (T.branches w).ncard = 2 ∨ (T.branches w).ncard = 4)
    {R : Type} (region : Finset E → R) (χ g : R → ℤ) {κ : (R → ι) → FirstEnds F → Type}
    [∀ φ e, Fintype (κ φ e)] (b : ∀ φ e, κ φ e → firstSpace V ε F (φ ∘ region) e)
    (b' : ∀ φ e, κ φ e → secondSpace V ε F (φ ∘ region) e)
    (hb : ∀ φ e, TensorNetwork.IsDualPair (edgeForm k θ V ε F (φ ∘ region) e) (b φ e) (b' φ e)) :
    shadowStateSum k θ V r ε F region χ g =
      ∑ᶠ φ : R → ι, (∏ᶠ Y : R, ribbonScalarDim k θ (V (φ Y)) ^ χ Y * r (φ Y) ^ g Y) *
        ∑ p : ∀ e, κ φ e, ∏ n, nodeValue k θ V ε F (φ ∘ region)
          (germVectorOf k V r ε F (φ ∘ region) (fun e => b φ e (p e)) fun e => b' φ e (p e)) n :=
  finsum_congr fun φ => congrArg _
    (vertexEdgeFactor_eq_dual_families ε F _ hval (b φ) (b' φ) (hb φ))

/-- The frame does not matter: first ends, listings and numberings, chosen in any way, give the
same state sum. -/
theorem shadowStateSum_eq_of_frames (hθ : IsRibbon θ)
    (h : ∀ i, θ.hom.app (V i) = r i ^ 2 • 𝟙 (V i)) (hr : ∀ i, r i ≠ 0) (hT : T.faces.Finite)
    (hval : ∀ w x, T.IsSingularEdge w x → (T.branches w).ncard = 2 ∨ (T.branches w).ncard = 4)
    {R : Type} (region : Finset E → R)
    (hreg : ∀ u s t, T.SameCorner u s t → region s = region t) (χ g : R → ℤ)
    (F G : T.GermFrame) :
    shadowStateSum k θ V r ε G region χ g = shadowStateSum k θ V r ε F region χ g :=
  finsum_congr fun φ => congrArg _ (vertexEdgeFactor_eq_of_frames hθ h hr hT hval
    (fun u s t hst => congrArg φ (hreg u s t hst)) F G)

open FurtherTheory.SimpleComplex in
/-- The colour of a triangle is that of the region it lies in: over one triangulation every frame
and every map that sends each triangle to its region give the state sum. -/
theorem isShadowStateSum_region_choices {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [DecidableEq F] {W : SimplicialComplex ℝ F} {ω : W.Orientation 4} {X : Set F} {z : k}
    (hV : ∀ i, θ.hom.app (V i) = r i ^ 2 • 𝟙 (V i)) (hr : ∀ i, r i ≠ 0)
    (h : IsShadowStateSum k θ V r ω X z) :
    ∃ (T : SimplicialComplex ℝ F) (ε : T.RegionOrientation)
      (L : ∀ Y : Regions X, RegionLineField ω X Y.1) (g : Regions X → ℤ), T.space = X ∧
      ∀ (G : T.GermFrame) (region : Finset F → Regions X),
        (∀ t ∈ T.faces, t.card = 3 →
          (region t).1 = regionAt X ((3 : ℝ)⁻¹ • ∑ y ∈ t, y)) →
        z = shadowStateSum k θ V r ε G region (fun Y => (L Y).surface.eulerChar) g := by
  obtain ⟨-, hθ, -, -, hX, T, ε, G₀, L, g, region₀, hT, rfl, hreg₀, -, rfl⟩ := h
  have hc (region : Finset F → Regions T.space) (φ : Regions T.space → ι)
      (h : ∀ t ∈ T.faces, t.card = 3 →
        (region t).1 = regionAt T.space ((3 : ℝ)⁻¹ • ∑ y ∈ t, y)) :
      Colours φ (φ ∘ region) := fun t ht h3 Y hY => by
    have hc : t.centroid ℝ id = (3 : ℝ)⁻¹ • ∑ y ∈ t, y := by
      rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
        (t.sum_centroidWeights_eq_one_of_nonempty ℝ (T.nonempty_of_mem_faces ht))]
      simp [Finset.smul_sum, h3]
    exact congrArg φ (Subtype.ext ((h t ht h3).trans (hc ▸ hY.symm)))
  refine ⟨T, ε, L, g, rfl, fun G region hreg => finsum_congr fun φ => congrArg _ ?_⟩
  refine vertexEdgeFactor_eq_of_colours (ε := ε) (ε' := ε) hT hX.1 hθ hV hr G G₀ (hc region φ hreg)
    (hc region₀ φ hreg₀) fun Y => ⟨rfl, ?_⟩
  have hY : regionAgree ε ε Y = true := by
    rw [regionAgree]
    split_ifs with h
    · obtain ⟨ht, h3, -⟩ := h.choose_spec
      obtain ⟨w, x, y, h1, h2, h3, e⟩ := Finset.card_eq_three.1 h3
      rw [e] at ht ⊢
      rw [agree_eq ε ε (isOrderedFace_triple.2 ⟨h1, h2, h3, ht⟩)]
      exact decide_eq_true rfl
    · rfl
  rw [hY]
  exact ⟨Iso.refl _⟩

end Choices

end Geometry.SimplicialComplex.StateSumSanity
