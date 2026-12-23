import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.StellarShapes
import Canon.Other.Proofs.Lemmas.StateSum.LocalMoves

/-!
# The elementary identities of the `SO(3)` weights from a spherical category

A spherical category with simple objects numbered by the even colours and a vertex on every
admissible triple, of trihedral and tetrahedral coefficients as values, has the Biedenharn–Elliott
identity and the identity of a new vertex in a tetrahedron for these coefficients.

## Main definitions and results

* `Canon.RobertsDouble.IsVertexFamily`
* `Canon.RobertsDouble.IsVertexFamily.hasMoveIdentities`
-/

open CategoryTheory MonoidalCategory Module

namespace Canon.RobertsDouble

open StateSum Finset

universe v u

variable {r : ℕ} {q : ℂˣ}

/-- The term of a tetrahedron in the order exchanging the first two vertices. -/
theorem tetrahedronTerm_swap01 (a b c d e f : ℕ) :
    tetrahedronTerm r q a b c d e f = tetrahedronTerm r q a c b d f e := by
  have h := tetrahedronTerm_perm (r := r) (q := q)
    (e := ![![0, a, b, f], ![a, 0, c, e], ![b, c, 0, d], ![f, e, d, 0]])
    (fun i j => by fin_cases i <;> fin_cases j <;> rfl) (Equiv.swap 0 1)
  simpa [Equiv.swap_apply_def] using h.symm

/-- The term of a tetrahedron in the order exchanging the middle vertices. -/
theorem tetrahedronTerm_swap12 (a b c d e f : ℕ) :
    tetrahedronTerm r q a b c d e f = tetrahedronTerm r q b a c e d f := by
  have h := tetrahedronTerm_perm (r := r) (q := q)
    (e := ![![0, a, b, f], ![a, 0, c, e], ![b, c, 0, d], ![f, e, d, 0]])
    (fun i j => by fin_cases i <;> fin_cases j <;> rfl) (Equiv.swap 1 2)
  simpa [Equiv.swap_apply_def] using h.symm

/-- The term of a tetrahedron in the order exchanging the last two vertices. -/
theorem tetrahedronTerm_swap23 (a b c d e f : ℕ) :
    tetrahedronTerm r q a b c d e f = tetrahedronTerm r q a f e d c b := by
  have h := tetrahedronTerm_perm (r := r) (q := q)
    (e := ![![0, a, b, f], ![a, 0, c, e], ![b, c, 0, d], ![f, e, d, 0]])
    (fun i j => by fin_cases i <;> fin_cases j <;> rfl) (Equiv.swap 2 3)
  simpa [Equiv.swap_apply_def] using h.symm

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RightRigidCategory C] [PivotalCategory C]
  [IsFiniteSemisimpleSpherical ℂ C] {J : Colour r → C}

/-- Vertices on the triples of even colours: none off the admissible triples, one on each
admissible triple up to a scalar, with the trihedral coefficient as pairing and the tetrahedral
coefficients as values of the tetrahedra. -/
structure IsVertexFamily (q : ℂˣ) (J : Colour r → C)
    (x : ∀ a b c, triangleSpace (J a) (J b) (J c))
    (y : ∀ a b c, dualTriangleSpace (J a) (J b) (J c)) : Prop where
  /-- The simple objects are those of the colours. -/
  complete : IsCompleteSimpleFamily ℂ J
  /-- Their dimensions are the weights of the colours. -/
  qdim_eq : ∀ a, qdim ℂ (J a) = colorWeight q a.1
  /-- No states off the admissible triples. -/
  finrank_zero : ∀ a b c : Colour r, ¬ IsAdmissibleTriple r a.1 b.1 c.1 →
    finrank ℂ (triangleSpace (J a) (J b) (J c)) = 0
  /-- A line of states on an admissible triple. -/
  finrank_one : ∀ a b c : Colour r, IsAdmissibleTriple r a.1 b.1 c.1 →
    finrank ℂ (triangleSpace (J a) (J b) (J c)) = 1
  /-- The pairing of a vertex with its dual. -/
  pairing : ∀ a b c : Colour r, IsAdmissibleTriple r a.1 b.1 c.1 →
    homTracePairing ℂ (J b) (J a ⊗ J c) (x a b c) (y a b c) = thetaCoefficient q a.1 b.1 c.1 ∧
      thetaCoefficient q a.1 b.1 c.1 ≠ 0
  /-- The positive tetrahedron. -/
  pos : ∀ a b c d e f : Colour r, IsAdmissibleSextuple r a.1 b.1 c.1 d.1 e.1 f.1 →
    tetrahedronPos ℂ (x d f b) (x c b a) (y d e c) (y e f a) =
      tetrahedralCoefficient q a.1 b.1 c.1 d.1 e.1 f.1
  /-- The negative tetrahedron. -/
  neg : ∀ a b c d e f : Colour r, IsAdmissibleSextuple r a.1 b.1 c.1 d.1 e.1 f.1 →
    tetrahedronNeg ℂ (x d e c) (x e f a) (y d f b) (y c b a) =
      tetrahedralCoefficient q a.1 b.1 c.1 d.1 e.1 f.1

namespace IsVertexFamily

variable {x : ∀ a b c, triangleSpace (J a) (J b) (J c)}
  {y : ∀ a b c, dualTriangleSpace (J a) (J b) (J c)} (h : IsVertexFamily q J x y)
include h

/-- Off the admissible triples the vertices vanish. -/
theorem eq_zero {a b c : Colour r} (hn : ¬ IsAdmissibleTriple r a.1 b.1 c.1) :
    x a b c = 0 ∧ y a b c = 0 := by
  have := finrank_zero_iff.1 (h.finrank_zero a b c hn)
  refine ⟨Subsingleton.elim _ _, (homTracePairing_flip_injective ℂ (J b) (J a ⊗ J c)) ?_⟩
  rw [map_zero]
  exact LinearMap.ext fun f => by rw [Subsingleton.elim f 0, map_zero, map_zero]

/-- A sum over dual bases is a multiple of the value at the vertices. -/
theorem sum_dual (a b c : Colour r)
    (F : triangleSpace (J a) (J b) (J c) → dualTriangleSpace (J a) (J b) (J c) → ℂ)
    (hF : ∀ (α β : ℂ) u v, F (α • u) (β • v) = α * β * F u v) :
    ∑ n, F (finBasis ℂ (J b ⟶ J a ⊗ J c) n)
        (traceDual (finBasis ℂ (J b ⟶ J a ⊗ J c)) n) =
      triangleInv r q a.1 b.1 c.1 * F (x a b c) (y a b c) := by
  by_cases hadm : IsAdmissibleTriple r a.1 b.1 c.1
  · obtain ⟨hθ, hne⟩ := h.pairing a b c hadm
    rw [triangleInv, if_pos hadm]
    have h1 : finrank ℂ (J b ⟶ J a ⊗ J c) = 1 := h.finrank_one a b c hadm
    have h2 : finrank ℂ (J a ⊗ J c ⟶ J b) = 1 := by
      rw [← Subspace.dual_finrank_eq, ← h1]
      exact (LinearEquiv.ofBijective _
        (homTracePairing_flip_bijective ℂ (J a ⊗ J c) (J b))).finrank_eq.symm
    have hx : x a b c ≠ 0 := fun e => hne (by rw [← hθ, e, map_zero, LinearMap.zero_apply])
    have hy : y a b c ≠ 0 := fun e => hne (by rw [← hθ, e, map_zero])
    have : Unique (Fin (finrank ℂ (J b ⟶ J a ⊗ J c))) := h1.symm ▸ Fin.instUnique
    rw [Fintype.sum_unique]
    obtain ⟨α, hα⟩ := exists_smul_eq_of_finrank_eq_one h1 hx
      (finBasis ℂ (J b ⟶ J a ⊗ J c) default)
    obtain ⟨β, hβ⟩ := exists_smul_eq_of_finrank_eq_one h2 hy
      (traceDual (finBasis ℂ (J b ⟶ J a ⊗ J c)) default)
    have hp := pairing_pairingDualBasis (homTracePairing ℂ (J b) (J a ⊗ J c))
      (homTracePairing_flip_bijective ℂ _ _) (finBasis ℂ (J b ⟶ J a ⊗ J c)) default default
    rw [← hα, ← hβ, map_smul, map_smul, LinearMap.smul_apply, hθ, if_pos rfl, smul_eq_mul,
      smul_eq_mul] at hp
    rw [← hα, ← hβ, hF]
    congr 1
    exact eq_inv_of_mul_eq_one_left (by linear_combination hp)
  · rw [triangleInv, if_neg hadm, zero_mul]
    have h0 := h.finrank_zero a b c hadm
    have : IsEmpty (Fin (finrank ℂ (J b ⟶ J a ⊗ J c))) := h0.symm ▸ Fin.isEmpty
    exact Fintype.sum_empty _

/-- The value of a positive tetrahedron on the vertices, for all colours. -/
theorem pos_eq (a b c d e f : Colour r) :
    tetrahedronPos ℂ (x d f b) (x c b a) (y d e c) (y e f a) =
      tetrahedronTerm r q a.1 b.1 c.1 d.1 e.1 f.1 := by
  by_cases hadm : IsAdmissibleSextuple r a.1 b.1 c.1 d.1 e.1 f.1
  · rw [tetrahedronTerm, if_pos hadm, h.pos _ _ _ _ _ _ hadm]
  rw [tetrahedronTerm, if_neg hadm]
  obtain hn | hn | hn | hn : ¬ IsAdmissibleTriple r d.1 f.1 b.1 ∨
      ¬ IsAdmissibleTriple r c.1 b.1 a.1 ∨ ¬ IsAdmissibleTriple r d.1 e.1 c.1 ∨
      ¬ IsAdmissibleTriple r e.1 f.1 a.1 := by
    simp only [← not_and_or]
    exact fun h' => hadm (by
      simp only [IsAdmissibleSextuple, IsAdmissibleTriple, Nat.even_iff] at h' ⊢
      omega)
  all_goals rw [tetrahedronPos, ← traceScalar_apply]
  all_goals simp [(h.eq_zero hn).1, (h.eq_zero hn).2]

/-- The value of a negative tetrahedron on the vertices, for all colours. -/
theorem neg_eq (a b c d e f : Colour r) :
    tetrahedronNeg ℂ (x d e c) (x e f a) (y d f b) (y c b a) =
      tetrahedronTerm r q a.1 b.1 c.1 d.1 e.1 f.1 := by
  by_cases hadm : IsAdmissibleSextuple r a.1 b.1 c.1 d.1 e.1 f.1
  · rw [tetrahedronTerm, if_pos hadm, h.neg _ _ _ _ _ _ hadm]
  rw [tetrahedronTerm, if_neg hadm]
  obtain hn | hn | hn | hn : ¬ IsAdmissibleTriple r d.1 f.1 b.1 ∨
      ¬ IsAdmissibleTriple r c.1 b.1 a.1 ∨ ¬ IsAdmissibleTriple r d.1 e.1 c.1 ∨
      ¬ IsAdmissibleTriple r e.1 f.1 a.1 := by
    simp only [← not_and_or]
    exact fun h' => hadm (by
      simp only [IsAdmissibleSextuple, IsAdmissibleTriple, Nat.even_iff] at h' ⊢
      omega)
  all_goals rw [tetrahedronNeg, ← traceScalar_apply]
  all_goals simp [(h.eq_zero hn).1, (h.eq_zero hn).2]

/-- Three tetrahedra round an edge, their common triangles evaluated at the vertices. -/
theorem sum_dual_three (a01 a02 a03 a04 a12 a14 a23 a24 a34 s : Colour r)
    (u : triangleSpace (J a34) (J a04) (J a03)) (u' : triangleSpace (J a23) (J a03) (J a02))
    (u'' : triangleSpace (J a12) (J a02) (J a01)) (v : dualTriangleSpace (J a34) (J a24) (J a23))
    (v' : dualTriangleSpace (J a24) (J a14) (J a12))
    (v'' : dualTriangleSpace (J a14) (J a04) (J a01)) :
    ∑ j, ∑ n, ∑ l,
        tetrahedronPos ℂ u' u'' (traceDual (finBasis ℂ (J s ⟶ J a23 ⊗ J a12)) j)
            (traceDual (finBasis ℂ (J a03 ⟶ J s ⊗ J a01)) n) *
          tetrahedronPos ℂ u (finBasis ℂ (J a03 ⟶ J s ⊗ J a01) n)
            (traceDual (finBasis ℂ (J a14 ⟶ J a34 ⊗ J s)) l) v'' *
          tetrahedronPos ℂ (finBasis ℂ (J a14 ⟶ J a34 ⊗ J s) l)
            (finBasis ℂ (J s ⟶ J a23 ⊗ J a12) j) v v' =
      triangleInv r q a23.1 s.1 a12.1 * triangleInv r q s.1 a03.1 a01.1 *
          triangleInv r q a34.1 a14.1 s.1 *
        (tetrahedronPos ℂ u' u'' (y a23 s a12) (y s a03 a01) *
          tetrahedronPos ℂ u (x s a03 a01) (y a34 a14 s) v'' *
          tetrahedronPos ℂ (x a34 a14 s) (x a23 s a12) v v') := by
  calc _ = ∑ j, ∑ n, triangleInv r q a34.1 a14.1 s.1 *
        (tetrahedronPos ℂ u' u'' (traceDual (finBasis ℂ (J s ⟶ J a23 ⊗ J a12)) j)
            (traceDual (finBasis ℂ (J a03 ⟶ J s ⊗ J a01)) n) *
          tetrahedronPos ℂ u (finBasis ℂ (J a03 ⟶ J s ⊗ J a01) n) (y a34 a14 s) v'' *
          tetrahedronPos ℂ (x a34 a14 s) (finBasis ℂ (J s ⟶ J a23 ⊗ J a12) j) v v') :=
        sum_congr rfl fun j _ => sum_congr rfl fun n _ => h.sum_dual a34 a14 s
          (fun e e' => tetrahedronPos ℂ u' u'' _ _ * tetrahedronPos ℂ u _ e' v'' *
            tetrahedronPos ℂ e _ v v') fun α β e e' => by
          simp only [tetrahedronPos, Linear.smul_comp, Linear.comp_smul,
            MonoidalLinear.smul_whiskerRight, scalar_catTrace_smul]
          ring
    _ = ∑ j, triangleInv r q s.1 a03.1 a01.1 * (triangleInv r q a34.1 a14.1 s.1 *
        (tetrahedronPos ℂ u' u'' (traceDual (finBasis ℂ (J s ⟶ J a23 ⊗ J a12)) j)
            (y s a03 a01) *
          tetrahedronPos ℂ u (x s a03 a01) (y a34 a14 s) v'' *
          tetrahedronPos ℂ (x a34 a14 s) (finBasis ℂ (J s ⟶ J a23 ⊗ J a12) j) v v')) :=
        sum_congr rfl fun j _ => h.sum_dual s a03 a01
          (fun e e' => triangleInv r q a34.1 a14.1 s.1 * (tetrahedronPos ℂ u' u'' _ e' *
            tetrahedronPos ℂ u e (y a34 a14 s) v'' * tetrahedronPos ℂ (x a34 a14 s) _ v v'))
          fun α β e e' => by
          simp only [tetrahedronPos, Linear.smul_comp, Linear.comp_smul,
            MonoidalLinear.whiskerLeft_smul, scalar_catTrace_smul]
          ring
    _ = _ := by
        rw [h.sum_dual a23 s a12
          (fun e e' => triangleInv r q s.1 a03.1 a01.1 * (triangleInv r q a34.1 a14.1 s.1 *
            (tetrahedronPos ℂ u' u'' e' (y s a03 a01) *
              tetrahedronPos ℂ u (x s a03 a01) (y a34 a14 s) v'' *
              tetrahedronPos ℂ (x a34 a14 s) e v v')))
          fun α β e e' => by
            simp only [tetrahedronPos, Linear.smul_comp, Linear.comp_smul,
              MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
              scalar_catTrace_smul]
            ring]
        ring

/-- The Biedenharn–Elliott identity, the new edge joining the second and the fourth of five
vertices. -/
theorem sum_three (a01 a02 a03 a04 a12 a14 a23 a24 a34 : Colour r) :
    ∑ s : Colour r, colorWeight q s.1 *
      (tetrahedronTerm r q a01.1 a02.1 a12.1 a23.1 s.1 a03.1 *
        tetrahedronTerm r q a01.1 a03.1 s.1 a34.1 a14.1 a04.1 *
        tetrahedronTerm r q a12.1 s.1 a23.1 a34.1 a24.1 a14.1 *
        (triangleInv r q a23.1 s.1 a12.1 * triangleInv r q s.1 a03.1 a01.1 *
          triangleInv r q a34.1 a14.1 s.1)) =
      tetrahedronTerm r q a02.1 a03.1 a23.1 a34.1 a24.1 a04.1 *
        tetrahedronTerm r q a01.1 a02.1 a12.1 a24.1 a14.1 a04.1 *
        triangleInv r q a24.1 a04.1 a02.1 := by
  have h3 := sum_three_pos (k := ℂ) h.complete (x a34 a04 a03) (x a23 a03 a02) (y a34 a24 a23)
    (x a12 a02 a01) (y a24 a14 a12) (y a14 a04 a01)
  have h2 := sum_two_pos (k := ℂ) (x a34 a04 a03) (x a23 a03 a02) (y a34 a24 a23)
    (x a12 a02 a01) (y a24 a14 a12) (y a14 a04 a01)
  rw [h.sum_dual a24 a04 a02
    (fun u v => tetrahedronPos ℂ (x a34 a04 a03) (x a23 a03 a02) (y a34 a24 a23) v *
      tetrahedronPos ℂ u (x a12 a02 a01) (y a24 a14 a12) (y a14 a04 a01))
    fun α β u v => by
      simp only [tetrahedronPos, Linear.smul_comp, Linear.comp_smul, scalar_catTrace_smul]
      ring] at h2
  rw [← h2, h.pos_eq a02 a03 a23 a34 a24 a04, h.pos_eq a01 a02 a12 a24 a14 a04] at h3
  refine Eq.trans (sum_congr rfl fun s _ => ?_) (h3.trans (mul_comm _ _))
  rw [h.qdim_eq, h.sum_dual_three, h.pos_eq a01 a02 a12 a23 s a03,
    h.pos_eq a01 a03 s a34 a14 a04, h.pos_eq a12 s a23 a34 a24 a14]
  ring

/-- The identity of a new vertex in a tetrahedron. -/
theorem sum_four (a02 a03 a04 a23 a24 a34 : Colour r) :
    ∑ a12 : Colour r, ∑ a01 : Colour r, ∑ a14 : Colour r, ∑ a13 : Colour r,
      colorWeight q a12.1 * colorWeight q a01.1 * colorWeight q a14.1 * colorWeight q a13.1 *
        (tetrahedronTerm r q a01.1 a02.1 a12.1 a24.1 a14.1 a04.1 *
          tetrahedronTerm r q a01.1 a02.1 a12.1 a23.1 a13.1 a03.1 *
          tetrahedronTerm r q a01.1 a03.1 a13.1 a34.1 a14.1 a04.1 *
          tetrahedronTerm r q a12.1 a13.1 a23.1 a34.1 a24.1 a14.1 *
          (triangleInv r q a12.1 a02.1 a01.1 * triangleInv r q a23.1 a13.1 a12.1 *
            triangleInv r q a13.1 a03.1 a01.1 * triangleInv r q a34.1 a14.1 a13.1 *
            triangleInv r q a14.1 a04.1 a01.1 * triangleInv r q a24.1 a14.1 a12.1)) =
      categoryDimension ℂ J h.complete *
        tetrahedronTerm r q a02.1 a03.1 a23.1 a34.1 a24.1 a04.1 := by
  have := h.complete.hasScalarEnd a02
  have h4 := sum_four_pos (k := ℂ) h.complete (x a34 a04 a03) (x a23 a03 a02) (y a34 a24 a23)
    (y a24 a04 a02)
  rw [h.pos_eq a02 a03 a23 a34 a24 a04] at h4
  simp only [h.sum_dual_three, mul_sum, h.qdim_eq] at h4
  refine Eq.trans (sum_congr rfl fun a12 _ => sum_congr rfl fun a01 _ => ?_) h4
  symm
  rw [sum_comm]
  refine sum_congr rfl fun a14 _ => ?_
  rw [sum_congr rfl fun i _ => sum_congr rfl fun m _ => sum_comm,
    sum_congr rfl fun i _ => sum_comm, sum_comm]
  refine sum_congr rfl fun a13 _ => ?_
  set c := colorWeight q a12.1 * colorWeight q a01.1 * colorWeight q a14.1 * colorWeight q a13.1 *
    (triangleInv r q a23.1 a13.1 a12.1 * triangleInv r q a13.1 a03.1 a01.1 *
      triangleInv r q a34.1 a14.1 a13.1) with hc
  calc _ = ∑ i, ∑ m, ∑ n, c *
        (tetrahedronNeg ℂ (finBasis ℂ (J a14 ⟶ J a24 ⊗ J a12) m)
            (finBasis ℂ (J a04 ⟶ J a14 ⊗ J a01) n) (y a24 a04 a02)
            (traceDual (finBasis ℂ (J a02 ⟶ J a12 ⊗ J a01)) i) *
          (tetrahedronPos ℂ (x a23 a03 a02) (finBasis ℂ (J a02 ⟶ J a12 ⊗ J a01) i)
              (y a23 a13 a12) (y a13 a03 a01) *
            tetrahedronPos ℂ (x a34 a04 a03) (x a13 a03 a01) (y a34 a14 a13)
              (traceDual (finBasis ℂ (J a04 ⟶ J a14 ⊗ J a01)) n) *
            tetrahedronPos ℂ (x a34 a14 a13) (x a23 a13 a12) (y a34 a24 a23)
              (traceDual (finBasis ℂ (J a14 ⟶ J a24 ⊗ J a12)) m))) :=
        sum_congr rfl fun i _ => sum_congr rfl fun m _ => sum_congr rfl fun n _ => by
          rw [hc]; ring
    _ = ∑ i, ∑ m, triangleInv r q a14.1 a04.1 a01.1 * (c *
        (tetrahedronNeg ℂ (finBasis ℂ (J a14 ⟶ J a24 ⊗ J a12) m)
            (x a14 a04 a01) (y a24 a04 a02)
            (traceDual (finBasis ℂ (J a02 ⟶ J a12 ⊗ J a01)) i) *
          (tetrahedronPos ℂ (x a23 a03 a02) (finBasis ℂ (J a02 ⟶ J a12 ⊗ J a01) i)
              (y a23 a13 a12) (y a13 a03 a01) *
            tetrahedronPos ℂ (x a34 a04 a03) (x a13 a03 a01) (y a34 a14 a13) (y a14 a04 a01) *
            tetrahedronPos ℂ (x a34 a14 a13) (x a23 a13 a12) (y a34 a24 a23)
              (traceDual (finBasis ℂ (J a14 ⟶ J a24 ⊗ J a12)) m)))) :=
        sum_congr rfl fun i _ => sum_congr rfl fun m _ => h.sum_dual a14 a04 a01
          (fun e e' => c * (tetrahedronNeg ℂ _ e (y a24 a04 a02) _ *
            (tetrahedronPos ℂ (x a23 a03 a02) _ (y a23 a13 a12) (y a13 a03 a01) *
              tetrahedronPos ℂ (x a34 a04 a03) (x a13 a03 a01) (y a34 a14 a13) e' *
              tetrahedronPos ℂ (x a34 a14 a13) (x a23 a13 a12) (y a34 a24 a23) _)))
          fun α β e e' => by
          simp only [tetrahedronPos, tetrahedronNeg, Linear.smul_comp, Linear.comp_smul,
            scalar_catTrace_smul]
          ring
    _ = ∑ i, triangleInv r q a24.1 a14.1 a12.1 * (triangleInv r q a14.1 a04.1 a01.1 * (c *
        (tetrahedronNeg ℂ (x a24 a14 a12) (x a14 a04 a01) (y a24 a04 a02)
            (traceDual (finBasis ℂ (J a02 ⟶ J a12 ⊗ J a01)) i) *
          (tetrahedronPos ℂ (x a23 a03 a02) (finBasis ℂ (J a02 ⟶ J a12 ⊗ J a01) i)
              (y a23 a13 a12) (y a13 a03 a01) *
            tetrahedronPos ℂ (x a34 a04 a03) (x a13 a03 a01) (y a34 a14 a13) (y a14 a04 a01) *
            tetrahedronPos ℂ (x a34 a14 a13) (x a23 a13 a12) (y a34 a24 a23)
              (y a24 a14 a12))))) :=
        sum_congr rfl fun i _ => h.sum_dual a24 a14 a12
          (fun e e' => triangleInv r q a14.1 a04.1 a01.1 * (c *
            (tetrahedronNeg ℂ e (x a14 a04 a01) (y a24 a04 a02) _ *
              (tetrahedronPos ℂ (x a23 a03 a02) _ (y a23 a13 a12) (y a13 a03 a01) *
                tetrahedronPos ℂ (x a34 a04 a03) (x a13 a03 a01) (y a34 a14 a13)
                  (y a14 a04 a01) *
                tetrahedronPos ℂ (x a34 a14 a13) (x a23 a13 a12) (y a34 a24 a23) e'))))
          fun α β e e' => by
          simp only [tetrahedronPos, tetrahedronNeg, Linear.smul_comp, Linear.comp_smul,
            MonoidalLinear.smul_whiskerRight, scalar_catTrace_smul]
          ring
    _ = _ := by
        rw [h.sum_dual a12 a02 a01
          (fun e e' => triangleInv r q a24.1 a14.1 a12.1 * (triangleInv r q a14.1 a04.1 a01.1 *
            (c * (tetrahedronNeg ℂ (x a24 a14 a12) (x a14 a04 a01) (y a24 a04 a02) e' *
              (tetrahedronPos ℂ (x a23 a03 a02) e (y a23 a13 a12) (y a13 a03 a01) *
                tetrahedronPos ℂ (x a34 a04 a03) (x a13 a03 a01) (y a34 a14 a13)
                  (y a14 a04 a01) *
                tetrahedronPos ℂ (x a34 a14 a13) (x a23 a13 a12) (y a34 a24 a23)
                  (y a24 a14 a12))))))
          fun α β e e' => by
            simp only [tetrahedronPos, tetrahedronNeg, Linear.smul_comp, Linear.comp_smul,
              MonoidalLinear.whiskerLeft_smul, scalar_catTrace_smul]
            ring,
          h.neg_eq a01 a02 a12 a24 a14 a04, h.pos_eq a01 a02 a12 a23 a13 a03,
          h.pos_eq a01 a03 a13 a34 a14 a04, h.pos_eq a12 a13 a23 a34 a24 a14, hc]
        ring

/-- A family of vertices gives the identities of the two elementary moves. -/
theorem hasMoveIdentities : HasMoveIdentities r q (categoryDimension ℂ J h.complete) where
  h_rotate _ _ _ := triangleInv_rotate _ _ _
  h_swap _ _ _ := triangleInv_swap _ _ _
  t_swap01 _ _ _ _ _ _ := tetrahedronTerm_swap01 _ _ _ _ _ _
  t_swap12 _ _ _ _ _ _ := tetrahedronTerm_swap12 _ _ _ _ _ _
  t_swap23 _ _ _ _ _ _ := tetrahedronTerm_swap23 _ _ _ _ _ _
  pentagon e01 e02 e03 e04 e12 e13 e14 e23 e24 := by
    rw [show tetrahedronTerm r q e01.1 e02.1 e12.1 e23.1 e13.1 e03.1 =
        tetrahedronTerm r q e03.1 e01.1 e13.1 e12.1 e23.1 e02.1 by
      rw [tetrahedronTerm_swap23 e01.1, tetrahedronTerm_swap12 e01.1,
        tetrahedronTerm_swap01 e03.1],
      show tetrahedronTerm r q e01.1 e02.1 e12.1 e24.1 e14.1 e04.1 =
        tetrahedronTerm r q e01.1 e04.1 e14.1 e24.1 e12.1 e02.1 from tetrahedronTerm_swap23 ..,
      show triangleInv r q e01.1 e02.1 e12.1 = triangleInv r q e12.1 e02.1 e01.1 by
        rw [triangleInv_rotate, triangleInv_swap, triangleInv_rotate, triangleInv_rotate]]
    rw [mul_comm (tetrahedronTerm r q e03.1 _ _ _ _ _)]
    refine Eq.trans (sum_congr rfl fun s _ => ?_)
      (h.sum_three e03 e01 e04 e02 e13 e23 e14 e12 e24)
    have h₁ : tetrahedronTerm r q e01.1 e03.1 e13.1 s.1 e14.1 e04.1 =
        tetrahedronTerm r q e03.1 e01.1 e13.1 e14.1 s.1 e04.1 := tetrahedronTerm_swap12 ..
    have h₂ : tetrahedronTerm r q e02.1 e03.1 e23.1 s.1 e24.1 e04.1 =
        tetrahedronTerm r q e03.1 e04.1 s.1 e24.1 e23.1 e02.1 := by
      rw [tetrahedronTerm_swap12 e02.1, tetrahedronTerm_swap23 e03.1]
    have h₃ : tetrahedronTerm r q e12.1 e13.1 e23.1 s.1 e24.1 e14.1 =
        tetrahedronTerm r q e13.1 s.1 e14.1 e24.1 e12.1 e23.1 := by
      rw [tetrahedronTerm_swap12 e12.1, tetrahedronTerm_swap23 e13.1, tetrahedronTerm_swap01 e13.1]
    rw [h₁, h₂, h₃, triangleInv_swap e03.1 e04.1 s.1, triangleInv_rotate e13.1 e14.1 s.1,
      triangleInv_swap e23.1 e24.1 s.1]
    have h₄ : triangleInv r q e04.1 e03.1 s.1 = triangleInv r q s.1 e04.1 e03.1 := by
      rw [triangleInv_rotate, triangleInv_rotate]
    rw [h₄]
    ring
  tetrahedronVertex e01 e02 e03 e12 e13 e23 := by
    rw [← h.sum_four e01 e02 e03 e12 e13 e23, sum_comm]
    refine sum_congr rfl fun a12 _ => sum_congr rfl fun p _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun a14 _ => sum_congr rfl fun a13 _ => ?_
    have hT : ∀ a b c d e f : ℕ, tetrahedronTerm r q a b c d e f =
        tetrahedronTerm r q b f d e c a := fun a b c d e f => by
      rw [tetrahedronTerm_swap12 a, tetrahedronTerm_swap23 b]
    rw [hT p.1 e01.1 a12.1 e13.1, hT p.1 e01.1 a12.1 e12.1, hT p.1 e02.1 a13.1,
      tetrahedronTerm_swap01 a12.1 a13.1, hT a12.1 e12.1]
    have hH : ∀ a b c : ℕ, triangleInv r q a b c = triangleInv r q a c b := fun a b c => by
      rw [triangleInv_swap, triangleInv_rotate]
    rw [triangleInv_rotate a12.1 e01.1, triangleInv_rotate a13.1 e02.1,
      triangleInv_rotate a14.1 e03.1, hH e12.1 a13.1, hH e23.1 a14.1, hH e13.1 a14.1]
    ring

end IsVertexFamily

end Canon.RobertsDouble
