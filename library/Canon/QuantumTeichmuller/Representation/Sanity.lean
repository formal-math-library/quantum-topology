/-
Tests for the numbers of ends of edges at punctures and the central elements built from them.
-/
import Canon.QuantumTeichmuller.Representation
import Canon.Lemmas.QuantumTeichmuller.TorusPattern
import Canon.Lemmas.QuantumTorus.RootOfUnity.Center
import Canon.Lemmas.Skein.ChekhovFock
import Canon.Lemmas.Surface.CentralLattice
import Canon.Surface.PuncturedTriangulation.Sanity
import Mathlib.Algebra.Ring.GeomSum

/-!
# Tests for the central elements attached to the punctures

* `endCount`: it is `0` off the punctures, at most `2`, and adds up to `2` over the punctures;
  on the tetrahedron an edge has one end at each of its two vertices and none at the others; on
  the torus with one puncture every edge has two ends at the puncture; on a single triangle a
  boundary edge has an end at both of its corners.
* `totalElement`: central for every triangulation; on the torus it is `q² X₀ X₁ X₂`.
* `punctureElement`: central without boundary edges and not central on a single triangle, where
  the element of the corner `1` is `q X₀ X₁`; `1` off the punctures; the product over the
  punctures is the square of the total element.
-/

namespace Surface.PuncturedIdealTriangulation.RepresentationSanity

variable {Sbar : Type*} [TopologicalSpace Sbar] {P : Set Sbar} {F E : Type*}

/-! ### The numbers of ends -/

/-- A point that is not a puncture is the end of no edge. -/
theorem endCount_of_not_mem (T : PuncturedIdealTriangulation Sbar P F E) {v : Sbar} (hv : v ∉ P)
    (e : E) : T.endCount v e = 0 := by
  classical
  obtain ⟨f, k, h⟩ := T.side_surjective e
  rw [T.endCount_eq v h, if_neg fun h' : T.cornerPoint f k = v => hv (h' ▸ T.cornerPoint_mem f k),
    if_neg fun h' : T.cornerPoint f (k + 1) = v => hv (h' ▸ T.cornerPoint_mem f (k + 1))]

/-- An edge has at most two ends at a point. -/
theorem endCount_le_two (T : PuncturedIdealTriangulation Sbar P F E) (v : Sbar) (e : E) :
    T.endCount v e ≤ 2 := by
  classical
  obtain ⟨f, k, h⟩ := T.side_surjective e
  rw [T.endCount_eq v h]
  split_ifs <;> omega

/-- Every edge has exactly two ends, all at the punctures. -/
theorem sum_endCount (T : PuncturedIdealTriangulation Sbar P F E) (s : Finset Sbar)
    (hs : P ⊆ s) (e : E) : ∑ v ∈ s, T.endCount v e = 2 := by
  classical
  obtain ⟨f, k, h⟩ := T.side_surjective e
  simp only [T.endCount_eq _ h, Finset.sum_add_distrib, Finset.sum_ite_eq,
    if_pos (Finset.mem_coe.1 (hs (T.cornerPoint_mem f k))),
    if_pos (Finset.mem_coe.1 (hs (T.cornerPoint_mem f (k + 1))))]

/-- The corner point is the image of the corner of the triangle. -/
theorem cornerPoint_tetrahedron (f : Fin 4) (i : Fin 3) :
    (((tetrahedron.cornerPoint f i : tetraBoundary) : stdSimplex ℝ (Fin 4)) : Fin 4 → ℝ)
      (tetraVertex f i) = 1 :=
  PuncturedTriangulationSanity.tetrahedron_spec.2.2 f i

/-- The corners of one face of the tetrahedron are three different punctures. -/
theorem cornerPoint_tetrahedron_injective (f : Fin 4) :
    Function.Injective (tetrahedron.cornerPoint f) := by
  intro i j h
  refine tetraVertex_injective f ?_
  by_contra hne
  have h0 := apply_eq_zero_of_apply_eq_one (cornerPoint_tetrahedron f i) (Ne.symm hne)
  rw [h, cornerPoint_tetrahedron f j] at h0
  exact one_ne_zero h0

/-- On the tetrahedron an edge has one end at each of its two vertices and no end at the third
vertex of a face on it. -/
theorem endCount_tetrahedron (f : Fin 4) (k : Fin 3) :
    tetrahedron.endCount (tetrahedron.cornerPoint f k) (tetrahedron.side f k) = 1 ∧
      tetrahedron.endCount (tetrahedron.cornerPoint f (k + 1)) (tetrahedron.side f k) = 1 ∧
      tetrahedron.endCount (tetrahedron.cornerPoint f (k + 2)) (tetrahedron.side f k) = 0 := by
  classical
  have hi := cornerPoint_tetrahedron_injective f
  have h1 : k + 1 ≠ k := by revert k; decide
  have h2 : k + 2 ≠ k := by revert k; decide
  have h3 : k + 2 ≠ k + 1 := by revert k; decide
  simp only [tetrahedron.endCount_eq _ rfl, hi.eq_iff]
  simp [h1, h1.symm, h2.symm, h3.symm]

/-- All corners of the torus go to one puncture. -/
theorem cornerPoint_torus (f : Fin 2) (k : Fin 3) :
    torus.cornerPoint f k = torus.cornerPoint 0 0 :=
  congrArg torus.toHomeomorph (mk_torus_corner f k)

/-- On the torus with one puncture every edge has both of its ends at the puncture. -/
theorem endCount_torus (e : Fin 3) : torus.endCount (torus.cornerPoint 0 0) e = 2 := by
  have h : torus.side 0 e = e := by
    fin_cases e <;> rfl
  rw [torus.endCount_eq _ h, cornerPoint_torus 0 e, cornerPoint_torus 0 (e + 1)]
  simp

/-- A boundary edge has two ends as well: on a single triangle the edge `k` has one end at the
corner `k`, one at the corner `k + 1` and none at the third corner. -/
theorem endCount_triangle (k : Fin 3) :
    triangle.endCount (triangle.cornerPoint () k) k = 1 ∧
      triangle.endCount (triangle.cornerPoint () (k + 1)) k = 1 ∧
      triangle.endCount (triangle.cornerPoint () (k + 2)) k = 0 := by
  classical
  have hi : Function.Injective (triangle.cornerPoint ()) := by
    intro i j h
    exact PuncturedTriangulationSanity.triangleCorner_injective h
  have h : triangle.side () k = k := rfl
  have h1 : k + 1 ≠ k := by revert k; decide
  have h2 : k + 2 ≠ k := by revert k; decide
  have h3 : k + 2 ≠ k + 1 := by revert k; decide
  simp only [triangle.endCount_eq _ h, hi.eq_iff]
  simp [h1, h1.symm, h2.symm, h3.symm]

/-! ### The elements -/

variable [Fintype F] {R : Type*} [CommRing R]

/-- A monomial whose exponent pairs to zero with every weight is central. -/
theorem monomial_mem_center {q : Rˣ} {side : F → Fin 3 → E} {k : E → ℤ}
    (h : ∀ l, edgeForm side k l = 0) :
    Skein.ChekhovFock.monomial q side k ∈ Subalgebra.center R (Skein.ChekhovFock R q side) := by
  rw [Skein.ChekhovFock.monomial_eq_e]
  refine (Skein.QuantumTorus.e_mem_center_iff k).2 fun l => ?_
  rw [h l, edgeForm_antisymm side l k, h l]
  simp

/-- The weight `1` on every edge pairs to zero with every weight, with or without boundary. -/
theorem edgeForm_one_eq_zero (side : F → Fin 3 → E) (l : E → ℤ) :
    edgeForm side (fun _ => 1) l = 0 := by
  rw [edgeForm_apply]
  refine Finset.sum_eq_zero fun f _ => ?_
  simp only [one_mul, Finset.sum_sub_distrib, sub_eq_zero]
  exact (Equiv.sum_comp (Equiv.addRight (1 : Fin 3)) fun k => l (side f k)).symm

/-- The total element is central. -/
theorem totalElement_mem_center (q : Rˣ) (T : PuncturedIdealTriangulation Sbar P F E) :
    T.totalElement q ∈ Subalgebra.center R (Skein.ChekhovFock R q T.side) :=
  monomial_mem_center (edgeForm_one_eq_zero T.side)

/-- Without boundary edges the number of ends at a point pairs to zero with every weight. -/
theorem edgeForm_endCount_eq_zero (T : PuncturedIdealTriangulation Sbar P F E)
    (hb : ∀ f k, ¬ IdealRealization.IsBoundarySide T.side f k) (v : Sbar) (l : E → ℤ) :
    edgeForm T.side (fun e => (T.endCount v e : ℤ)) l = 0 := by
  classical
  have hx : ∀ f j, ((T.endCount v (T.side f j) : ℕ) : ℤ) =
      (if T.cornerPoint f j = v then 1 else 0) + if T.cornerPoint f (j + 1) = v then 1 else 0 := by
    intro f j
    rw [T.endCount_eq v rfl]
    push_cast
    rfl
  rw [edgeForm_eq_sum_sideJump T.side_le_two hb
    (x := fun f j => if T.cornerPoint f j = v then 1 else 0) hx]
  refine Finset.sum_eq_zero fun p _ => ?_
  have hp := IdealRealization.partner_spec (hb p.1 p.2)
  have h' := T.cornerPoint_eq_of_side_eq (f := (IdealRealization.partner T.side p.1 p.2).1)
    (k := (IdealRealization.partner T.side p.1 p.2).2) (g := p.1) (l := p.2) hp.1 hp.2
  simp only [sideJump, h', sub_self, mul_zero]

/-- Without boundary edges the element of a puncture is central. -/
theorem punctureElement_mem_center (q : Rˣ) (T : PuncturedIdealTriangulation Sbar P F E)
    (hb : ∀ f k, ¬ IdealRealization.IsBoundarySide T.side f k) (v : Sbar) :
    T.punctureElement q v ∈ Subalgebra.center R (Skein.ChekhovFock R q T.side) :=
  monomial_mem_center (edgeForm_endCount_eq_zero T hb v)

/-- The element of a point that is not a puncture is `1`. -/
theorem punctureElement_of_not_mem (q : Rˣ) (T : PuncturedIdealTriangulation Sbar P F E)
    {v : Sbar} (hv : v ∉ P) : T.punctureElement q v = 1 := by
  have h : (fun e => (T.endCount v e : ℤ)) = 0 := by
    funext e
    simp [endCount_of_not_mem T hv e]
  unfold punctureElement
  rw [h]
  exact Skein.ChekhovFock.monomial_zero q T.side

/-- The product of the elements of the punctures is the square of the total element. -/
theorem prod_punctureElement (q : Rˣ) (T : PuncturedIdealTriangulation Sbar P F E)
    (hb : ∀ f k, ¬ IdealRealization.IsBoundarySide T.side f k) {p : ℕ} (v : Fin p → Sbar)
    (hv : Function.Injective v) (hP : Set.range v = P) :
    (List.ofFn fun j => T.punctureElement q (v j)).prod = T.totalElement q * T.totalElement q := by
  classical
  have key : ∀ (m : ℕ) (w : Fin m → Sbar),
      (List.ofFn fun j => T.punctureElement q (w j)).prod =
        Skein.ChekhovFock.monomial q T.side fun e => ∑ j, (T.endCount (w j) e : ℤ) := by
    intro m
    induction m with
    | zero =>
      intro w
      rw [List.ofFn_zero, List.prod_nil, ← Skein.ChekhovFock.monomial_zero q T.side]
      congr 1
    | succ m ih =>
      intro w
      rw [List.ofFn_succ, List.prod_cons, ih, punctureElement,
        Skein.ChekhovFock.monomial_mul_monomial, edgeForm_endCount_eq_zero T hb (w 0), zpow_zero,
        Units.val_one, one_smul]
      congr 1
      funext e
      simp [Fin.sum_univ_succ]
  rw [key, totalElement, Skein.ChekhovFock.monomial_mul_monomial, edgeForm_one_eq_zero,
    zpow_zero, Units.val_one, one_smul]
  congr 1
  funext e
  have hsum := sum_endCount T (Finset.univ.map ⟨v, hv⟩) (by simp [← hP]) e
  rw [Finset.sum_map] at hsum
  simp only [Pi.add_apply]
  exact_mod_cast hsum

/-- On the torus with one puncture the total element is `q² X₀ X₁ X₂`, with the generators taken
in the order of the sides. -/
theorem totalElement_torus (q : Rˣ) :
    torus.totalElement q = ((q ^ (2 : ℤ) : Rˣ) : R) •
      ((Skein.ChekhovFock.gen q torus.side 0 : Skein.ChekhovFock R q torus.side) *
        Skein.ChekhovFock.gen q torus.side 1 * Skein.ChekhovFock.gen q torus.side 2) := by
  have h : ∑ u : Fin 3, ∑ v ∈ Finset.Ioi u, (1 : ℤ) * 1 *
      edgeForm torusPattern (Pi.single u 1) (Pi.single v 1) = -2 := by
    simp only [edgeForm_apply]
    decide
  rw [totalElement, Skein.ChekhovFock.monomial_eq_weylOrdering_of_bijective q torus.side id
    Function.bijective_id, Skein.weylOrdering]
  simp only [id]
  rw [show torus.side = torusPattern from rfl] at *
  rw [h, neg_neg]
  simp [List.ofFn_succ, mul_assoc]

/-- The element of the puncture of the torus is the square of the total element. -/
theorem punctureElement_torus (q : Rˣ) :
    torus.punctureElement q (torus.cornerPoint 0 0) =
      torus.totalElement q * torus.totalElement q := by
  rw [totalElement, Skein.ChekhovFock.monomial_mul_monomial, edgeForm_one_eq_zero, zpow_zero,
    Units.val_one, one_smul, punctureElement]
  congr 1
  funext e
  simp [endCount_torus]

/-- On a single triangle the element of the corner `1`, at which the edges `0` and `1` end, is
`q X₀ X₁`. -/
theorem punctureElement_triangle (q : Rˣ) :
    triangle.punctureElement q (triangle.cornerPoint () 1) = ((q : Rˣ) : R) •
      ((Skein.ChekhovFock.gen q triangle.side 0 : Skein.ChekhovFock R q triangle.side) *
        Skein.ChekhovFock.gen q triangle.side 1) := by
  have hk : (fun e => (triangle.endCount (triangle.cornerPoint () 1) e : ℤ)) =
      Pi.single 0 1 + Pi.single 1 1 := by
    funext e
    have h0 := (endCount_triangle 0).2.1
    have h1 := (endCount_triangle 1).1
    have h2 := (endCount_triangle 2).2.2
    fin_cases e <;> simp_all
  rw [punctureElement, hk, Skein.ChekhovFock.monomial_single_add_single]
  have h : edgeForm triangle.side (Pi.single (0 : Fin 3) 1) (Pi.single 1 1) = -1 := by
    rw [edgeForm_apply, show triangle.side = fun _ k => k from rfl]
    decide
  simp [h]

/-- On a single triangle the element of a corner is not central when `q² ≠ 1`. -/
theorem punctureElement_triangle_not_mem_center [Nontrivial R] (q : Rˣ) (hq : q ^ (2 : ℤ) ≠ 1) :
    triangle.punctureElement q (triangle.cornerPoint () 1) ∉
      Subalgebra.center R (Skein.ChekhovFock R q triangle.side) := by
  intro h
  rw [punctureElement, Skein.ChekhovFock.monomial_eq_e] at h
  have hc := (Skein.QuantumTorus.e_mem_center_iff _).1 h (Pi.single 0 1)
  have h0 := (endCount_triangle 0).2.1
  have h1 := (endCount_triangle 1).1
  have h2 := (endCount_triangle 2).2.2
  simp only [show (0 : Fin 3) + 1 = 1 from rfl] at h0
  simp only [show (2 : Fin 3) + 2 = 1 from rfl] at h2
  rw [show (fun e => (triangle.endCount (triangle.cornerPoint () 1) e : ℤ)) = ![1, 1, 0] from
    funext fun e => by fin_cases e <;> simp [h0, h1, h2]] at hc
  have he : edgeForm triangle.side (![1, 1, 0] : Fin 3 → ℤ) (Pi.single 0 1) -
      edgeForm triangle.side (Pi.single 0 1) ![1, 1, 0] = 2 := by
    rw [edgeForm_apply, edgeForm_apply, show triangle.side = fun _ k => k from rfl]
    decide
  rw [he] at hc
  exact hq hc

end Surface.PuncturedIdealTriangulation.RepresentationSanity
