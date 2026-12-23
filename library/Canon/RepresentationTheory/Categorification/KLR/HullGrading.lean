import Canon.RepresentationTheory.Categorification.KLR.Module
import Canon.Algebra.RingQuot.WordGrading

noncomputable section

open QuiverHecke FreeAlgebra WordGrading

namespace SimpleGraph

variable {I : Type*} (G : SimpleGraph I) (k : Type*) [CommRing k] {m : ℕ}

open scoped Classical in
/-- KL's pairing `i·j` on vertices: `2` on the diagonal, `-1` on an edge, `0` otherwise. -/
def klrPair (x y : I) : ℤ := if x = y then 2 else if G.Adj x y then -1 else 0

/-- The part `d` of the free algebra on the generators, for `klrDegree`. -/
abbrev klrFreePart (m : ℕ) (d : ℤ) : Submodule k (FreeAlgebra k (Gen I m)) :=
  wordPart (R := k) G.klrDegree (FreeAlgebra.ι k) d

variable {G}

/-- `i·j = j·i`. -/
theorem klrPair_comm (x y : I) : G.klrPair x y = G.klrPair y x := by
  unfold klrPair
  by_cases h : x = y
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]
    by_cases ha : G.Adj x y
    · rw [if_pos ha, if_pos ha.symm]
    · rw [if_neg ha, if_neg fun h' => ha h'.symm]

/-- `i·i = 2`. -/
theorem klrPair_self (x : I) : G.klrPair x x = 2 := if_pos rfl

/-- `deg 1_ν = 0`. -/
theorem klrDegree_idem (ν : Fin m → I) : G.klrDegree (.idem ν) = 0 := rfl

/-- `deg x_{a,ν} = 2`. -/
theorem klrDegree_dot (a : Fin m) (ν : Fin m → I) : G.klrDegree (.dot a ν) = 2 :=
  rfl

/-- `deg τ_{c,ν} = -ν_c·ν_{c+1}`. -/
theorem klrDegree_cross (c : Fin (m - 1)) (ν : Fin m → I) :
    G.klrDegree (.cross c ν) = -G.klrPair (ν (lft c)) (ν (rgt c)) := rfl

/-- A generator lies in the free part of any weight equal to its degree. -/
theorem ι_mem_klrFreePart (g : Gen I m) {d : ℤ} (h : G.klrDegree g = d) :
    ι k g ∈ G.klrFreePart k m d :=
  mem_wordPart_of_eq (mem_wordPart_gen g) h

/-- The monomials of KL's `Q_{xy}` have `2 (s₀ + s₁) = -2 x·y`. -/
theorem klrQ_support_deg {x y : I} {s : Fin 2 →₀ ℕ}
    (hs : s ∈ ((G.klrQ.map (MvPolynomial.map (Int.castRingHom k))) x y).support) :
    2 * ((s 0 : ℤ) + s 1) = -2 * G.klrPair x y := by
  rw [Matrix.map_apply] at hs
  replace hs := MvPolynomial.support_map_subset _ _ hs
  unfold klrQ at hs
  unfold klrPair
  by_cases hxy : x = y
  · rw [if_pos hxy, MvPolynomial.support_zero] at hs
    exact absurd hs (Finset.notMem_empty s)
  · rw [if_neg hxy] at hs ⊢
    by_cases ha : G.Adj x y
    · rw [if_pos ha] at hs ⊢
      rcases Finset.mem_union.1 (MvPolynomial.support_add hs) with h | h
      · rw [MvPolynomial.support_X, Finset.mem_singleton] at h
        subst h; norm_num [Finsupp.single_apply]
      · rw [MvPolynomial.support_X, Finset.mem_singleton] at h
        subst h; norm_num [Finsupp.single_apply]
    · rw [if_neg ha] at hs ⊢
      rw [MvPolynomial.support_one, Finset.mem_singleton] at hs
      subst hs; norm_num

variable (G)

/-- Family `idem`: `1_ν 1_ν′ = δ_{νν′} 1_ν`, degree `0`. -/
theorem klrRel_idem_homogeneous [DecidableEq (Fin m → I)] (ν ν' : Fin m → I) :
    ∃ d, ι k (Gen.idem ν) * ι k (Gen.idem ν') ∈ G.klrFreePart k m d ∧
      (if ν = ν' then ι k (Gen.idem ν) else 0) ∈ G.klrFreePart k m d := by
  refine ⟨0, mem_wordPart_of_eq (mul_mem_wordPart (ι_mem_klrFreePart k _ rfl)
    (ι_mem_klrFreePart k _ rfl)) (by rw [klrDegree_idem, klrDegree_idem, add_zero]), ?_⟩
  split_ifs
  · exact ι_mem_klrFreePart k _ rfl
  · exact Submodule.zero_mem _

/-- Family `dot`: `x_{a,ν} = 1_ν x_{a,ν} 1_ν`, degree `2`. -/
theorem klrRel_dot_homogeneous (a : Fin m) (ν : Fin m → I) :
    ∃ d, ι k (Gen.dot a ν) ∈ G.klrFreePart k m d ∧
      ι k (Gen.idem ν) * ι k (Gen.dot a ν) * ι k (Gen.idem ν) ∈ G.klrFreePart k m d :=
  ⟨_, ι_mem_klrFreePart k _ rfl, mem_wordPart_of_eq (mul_mem_wordPart (mul_mem_wordPart
    (ι_mem_klrFreePart k _ rfl) (ι_mem_klrFreePart k _ rfl)) (ι_mem_klrFreePart k _ rfl))
    (by rw [klrDegree_idem, zero_add, add_zero])⟩

/-- Family `cross`: `τ_{i,ν} = 1_{s_i ν} τ_{i,ν} 1_ν`, degree `deg τ_{i,ν}`. -/
theorem klrRel_cross_homogeneous (i : Fin (m - 1)) (ν : Fin m → I) :
    ∃ d, ι k (Gen.cross i ν) ∈ G.klrFreePart k m d ∧
      ι k (Gen.idem (ν ∘ sw i)) * ι k (Gen.cross i ν) * ι k (Gen.idem ν) ∈
        G.klrFreePart k m d :=
  ⟨_, ι_mem_klrFreePart k _ rfl, mem_wordPart_of_eq (mul_mem_wordPart (mul_mem_wordPart
    (ι_mem_klrFreePart k _ rfl) (ι_mem_klrFreePart k _ rfl)) (ι_mem_klrFreePart k _ rfl))
    (by rw [klrDegree_idem, klrDegree_idem, zero_add, add_zero])⟩

/-- Family `dot_comm`: dots commute, degree `4`. -/
theorem klrRel_dot_comm_homogeneous (a b : Fin m) (ν : Fin m → I) :
    ∃ d, ι k (Gen.dot a ν) * ι k (Gen.dot b ν) ∈ G.klrFreePart k m d ∧
      ι k (Gen.dot b ν) * ι k (Gen.dot a ν) ∈ G.klrFreePart k m d :=
  ⟨_, mul_mem_wordPart (ι_mem_klrFreePart k _ rfl) (ι_mem_klrFreePart k _ rfl),
    mem_wordPart_of_eq (mul_mem_wordPart (ι_mem_klrFreePart k _ rfl)
      (ι_mem_klrFreePart k _ rfl)) (by rw [klrDegree_dot, klrDegree_dot])⟩

/-- Family `quad`: `τ_{i,s_iν} τ_{i,ν} = Q_{ν_i ν_{i+1}}(x_i, x_{i+1}) 1_ν`, degree
`-2 ν_i·ν_{i+1}`. -/
theorem klrRel_quad_homogeneous (i : Fin (m - 1)) (ν : Fin m → I) :
    ∃ d, ι k (Gen.cross i (ν ∘ sw i)) * ι k (Gen.cross i ν) ∈ G.klrFreePart k m d ∧
      evalMul ((G.klrQ.map (MvPolynomial.map (Int.castRingHom k))) (ν (lft i)) (ν (rgt i)))
        ![ι k (Gen.dot (lft i) ν), ι k (Gen.dot (rgt i) ν)] (ι k (Gen.idem ν)) ∈
          G.klrFreePart k m d := by
  refine ⟨-2 * G.klrPair (ν (lft i)) (ν (rgt i)), mem_wordPart_of_eq (mul_mem_wordPart
    (ι_mem_klrFreePart k _ rfl) (ι_mem_klrFreePart k _ rfl)) ?_, ?_⟩
  · rw [klrDegree_cross, klrDegree_cross, Function.comp_apply, Function.comp_apply, sw,
      Equiv.swap_apply_left, Equiv.swap_apply_right, klrPair_comm (ν (rgt i))]
    ring
  · refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ ?_
    have h := klrQ_support_deg k hs
    have hy : ∀ j : Fin 2, (![ι k (Gen.dot (lft i) ν), ι k (Gen.dot (rgt i) ν)] j) ^ s j ∈
        G.klrFreePart k m (s j • 2) := by
      intro j
      fin_cases j
      · exact pow_mem_wordPart (ι_mem_klrFreePart k _ (klrDegree_dot _ _)) _
      · exact pow_mem_wordPart (ι_mem_klrFreePart k _ (klrDegree_dot _ _)) _
    refine mem_wordPart_of_eq (mul_mem_wordPart (prod_ofFn_mem_wordPart _ _ hy)
      (ι_mem_klrFreePart k _ (klrDegree_idem ν))) ?_
    rw [List.sum_ofFn, Fin.sum_univ_two, add_zero, nsmul_eq_mul, nsmul_eq_mul]
    linarith

/-- `s_c` fixes every strand other than `c`, `c + 1`. -/
theorem sw_apply_of_ne {c : Fin (m - 1)} {x : Fin m} (h1 : x.1 ≠ c.1) (h2 : x.1 ≠ c.1 + 1) :
    sw c x = x :=
  Equiv.swap_apply_of_ne_of_ne (fun e => h1 (congrArg Fin.val e))
    (fun e => h2 (congrArg Fin.val e))

/-- Family `far`: distant crossings commute; both sides have degree
`-ν_i·ν_{i+1} - ν_j·ν_{j+1}`. -/
theorem klrRel_far_homogeneous (i j : Fin (m - 1)) (ν : Fin m → I)
    (h : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1) :
    ∃ d, ι k (Gen.cross i (ν ∘ sw j)) * ι k (Gen.cross j ν) ∈ G.klrFreePart k m d ∧
      ι k (Gen.cross j (ν ∘ sw i)) * ι k (Gen.cross i ν) ∈ G.klrFreePart k m d := by
  have hi1 : sw j (lft i) = lft i := sw_apply_of_ne (by simp only [lft]; omega)
    (by simp only [lft]; omega)
  have hi2 : sw j (rgt i) = rgt i := sw_apply_of_ne (by simp only [rgt]; omega)
    (by simp only [rgt]; omega)
  have hj1 : sw i (lft j) = lft j := sw_apply_of_ne (by simp only [lft]; omega)
    (by simp only [lft]; omega)
  have hj2 : sw i (rgt j) = rgt j := sw_apply_of_ne (by simp only [rgt]; omega)
    (by simp only [rgt]; omega)
  refine ⟨_, mul_mem_wordPart (ι_mem_klrFreePart k _ rfl) (ι_mem_klrFreePart k _ rfl),
    mem_wordPart_of_eq (mul_mem_wordPart (ι_mem_klrFreePart k _ rfl)
      (ι_mem_klrFreePart k _ rfl)) ?_⟩
  rw [klrDegree_cross, klrDegree_cross, klrDegree_cross, klrDegree_cross, Function.comp_apply,
    Function.comp_apply, Function.comp_apply, Function.comp_apply, hi1, hi2, hj1, hj2]
  ring

open scoped Classical in
/-- Family `mixed`: `τ_{i,ν} x_{a,ν} - x_{s_i a, s_i ν} τ_{i,ν} = ∓1_ν` (equal labels) or `0`;
the left side has degree `2 - ν_i·ν_{i+1}`, which is `0` when `ν_i = ν_{i+1}`. -/
theorem klrRel_mixed_homogeneous (i : Fin (m - 1)) (a : Fin m) (ν : Fin m → I) :
    ∃ d, ι k (Gen.cross i ν) * ι k (Gen.dot a ν) -
        ι k (Gen.dot (sw i a) (ν ∘ sw i)) * ι k (Gen.cross i ν) ∈ G.klrFreePart k m d ∧
      (if ν (lft i) = ν (rgt i) then (if a = lft i then -ι k (Gen.idem ν) else
        if a = rgt i then ι k (Gen.idem ν) else 0) else 0) ∈ G.klrFreePart k m d := by
  refine ⟨G.klrDegree (Gen.cross i ν) + 2, Submodule.sub_mem _ (mul_mem_wordPart
    (ι_mem_klrFreePart k _ rfl) (ι_mem_klrFreePart k _ (klrDegree_dot _ _)))
    (mem_wordPart_of_eq (mul_mem_wordPart (ι_mem_klrFreePart k _ (klrDegree_dot _ _))
      (ι_mem_klrFreePart k _ rfl)) ?_), ?_⟩
  · exact add_comm _ _
  · by_cases hν : ν (lft i) = ν (rgt i)
    · have hd : G.klrDegree (Gen.cross i ν) + 2 = 0 := by
        rw [klrDegree_cross, hν, klrPair_self]; norm_num
      rw [if_pos hν, hd]
      split_ifs
      · exact Submodule.neg_mem _ (ι_mem_klrFreePart k _ rfl)
      · exact ι_mem_klrFreePart k _ rfl
      · exact Submodule.zero_mem _
    · rw [if_neg hν]
      exact Submodule.zero_mem _

open scoped Classical in
/-- Family `braid`: both words of the left side have degree `-(ν₀·ν₁ + ν₀·ν₂ + ν₁·ν₂)` (strands
`i, i+1, i+2`); the right side is nonzero only when `ν₀ = ν₂`, and then its monomials have the same
degree by `klrQ_support_deg`. -/
theorem klrRel_braid_homogeneous (i j : Fin (m - 1)) (ν : Fin m → I) (h : j.1 = i.1 + 1) :
    ∃ d, ι k (Gen.cross j (ν ∘ sw j ∘ sw i)) * ι k (Gen.cross i (ν ∘ sw j)) *
        ι k (Gen.cross j ν) - ι k (Gen.cross i (ν ∘ sw i ∘ sw j)) *
        ι k (Gen.cross j (ν ∘ sw i)) * ι k (Gen.cross i ν) ∈ G.klrFreePart k m d ∧
      (if ν (lft i) = ν (rgt j) then
        braidRHS ((G.klrQ.map (MvPolynomial.map (Int.castRingHom k))) (ν (lft i)) (ν (rgt i)))
          (ι k (Gen.dot (lft i) ν)) (ι k (Gen.dot (rgt i) ν)) (ι k (Gen.dot (rgt j) ν))
          (ι k (Gen.idem ν)) else 0) ∈ G.klrFreePart k m d := by
  have hb : rgt i = lft j := Fin.ext (by simp only [lft, rgt]; omega)
  have s1 : sw i (lft i) = lft j := by rw [sw, Equiv.swap_apply_left, hb]
  have s2 : sw i (lft j) = lft i := by rw [← hb, sw, Equiv.swap_apply_right]
  have s3 : sw i (rgt j) = rgt j := sw_apply_of_ne (by simp only [rgt]; omega)
    (by simp only [rgt]; omega)
  have s4 : sw j (lft i) = lft i := sw_apply_of_ne (by simp only [lft]; omega)
    (by simp only [lft]; omega)
  have s5 : sw j (lft j) = rgt j := by rw [sw, Equiv.swap_apply_left]
  have s6 : sw j (rgt j) = lft j := by rw [sw, Equiv.swap_apply_right]
  refine ⟨-(G.klrPair (ν (lft i)) (ν (lft j)) + G.klrPair (ν (lft i)) (ν (rgt j)) +
      G.klrPair (ν (lft j)) (ν (rgt j))), Submodule.sub_mem _
    (mem_wordPart_of_eq (mul_mem_wordPart (mul_mem_wordPart (ι_mem_klrFreePart k _ rfl)
      (ι_mem_klrFreePart k _ rfl)) (ι_mem_klrFreePart k _ rfl)) ?_)
    (mem_wordPart_of_eq (mul_mem_wordPart (mul_mem_wordPart (ι_mem_klrFreePart k _ rfl)
      (ι_mem_klrFreePart k _ rfl)) (ι_mem_klrFreePart k _ rfl)) ?_), ?_⟩
  · simp only [klrDegree_cross, Function.comp_apply, hb, s2, s3, s4, s5, s6]
    ring
  · simp only [klrDegree_cross, Function.comp_apply, hb, s1, s2, s3, s4, s5]
    ring
  · by_cases hc : ν (lft i) = ν (rgt j)
    · rw [if_pos hc]
      refine Submodule.sum_mem _ fun s hs => Submodule.sum_mem _ fun p hp =>
        Submodule.smul_mem _ _ ?_
      have hsd := klrQ_support_deg k hs
      have hp' := Finset.mem_range.1 hp
      refine mem_wordPart_of_eq (mul_mem_wordPart (mul_mem_wordPart (mul_mem_wordPart
        (pow_mem_wordPart (ι_mem_klrFreePart k _ (klrDegree_dot _ _)) _)
        (pow_mem_wordPart (ι_mem_klrFreePart k _ (klrDegree_dot _ _)) _))
        (pow_mem_wordPart (ι_mem_klrFreePart k _ (klrDegree_dot _ _)) _))
        (ι_mem_klrFreePart k _ (klrDegree_idem ν))) ?_
      have hcast : ((s 0 - 1 - p : ℕ) : ℤ) = (s 0 : ℤ) - 1 - p := by omega
      rw [nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, hcast, add_zero, ← hc, klrPair_self,
        klrPair_comm (ν (lft j)) (ν (lft i))]
      rw [hb] at hsd
      linarith
    · rw [if_neg hc]
      exact Submodule.zero_mem _

open scoped Classical in
/-- All eight families of `Rel` at KL's `Q` (and the empty set of extra relations) are
homogeneous for `klrDegree`. -/
theorem klrRel_homogeneous : ∀ ⦃a b : FreeAlgebra k (Gen I m)⦄,
    (Rel (G.klrQ.map (MvPolynomial.map (Int.castRingHom k))) a b ∨
      a ∈ (∅ : Set (FreeAlgebra k (Gen I m))) ∧ b = 0) →
      ∃ d, a ∈ G.klrFreePart k m d ∧ b ∈ G.klrFreePart k m d := by
  rintro a b (h | ⟨ha, -⟩)
  · cases h with
    | idem ν ν' => exact G.klrRel_idem_homogeneous k ν ν'
    | dot a ν => exact G.klrRel_dot_homogeneous k a ν
    | cross i ν => exact G.klrRel_cross_homogeneous k i ν
    | dot_comm a b ν => exact G.klrRel_dot_comm_homogeneous k a b ν
    | quad i ν => exact G.klrRel_quad_homogeneous k i ν
    | far i j ν h => exact G.klrRel_far_homogeneous k i j ν h
    | braid i j ν h => exact G.klrRel_braid_homogeneous k i j ν h
    | mixed i a ν => exact G.klrRel_mixed_homogeneous k i a ν
  · exact absurd ha (Set.notMem_empty a)

/-- (a) **The hull is graded**: on `m` strands, `R = ⊕_d klrGradedPart k m d` internally
(stated as `klrGradedPart_isInternal`, not proved here). -/
theorem isInternal_klrGradedPart (m : ℕ) : DirectSum.IsInternal (G.klrGradedPart k m) :=
  isInternal_wordPart (G.klrRel_homogeneous k)

/-- The hull is `ℤ`-graded by KL's degrees (= `klrGradedPart_isInternal`, proved: `hullGraded`).
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
p. 25, prose. -/
def HullGraded : Prop := ∀ m : ℕ, DirectSum.IsInternal (G.klrGradedPart k m)

/-- `HullGraded` holds, for every graph and every commutative ring. -/
theorem hullGraded : G.HullGraded k := G.isInternal_klrGradedPart k

/-- The hull on `m` strands as a graded `k`-algebra; its decomposition is built from the weight map
`WordGrading.weightQuot`, not chosen from `isInternal_klrGradedPart`. -/
instance klrGradedAlgebra (m : ℕ) : GradedAlgebra (G.klrGradedPart k m) :=
  gradedAlgebra (G.klrRel_homogeneous k)

end SimpleGraph
