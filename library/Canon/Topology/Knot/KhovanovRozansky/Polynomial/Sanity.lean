import Canon.Topology.Knot.KhovanovRozansky.Polynomial

universe u

open MvPolynomial

namespace MarkedDiagram.KRPolynomialSanity

/-- The diagram of the markless circles `O` and nothing else. -/
abbrev onlyCircles (O : Type) [Fintype O] : MarkedDiagram where
  M := Empty
  C := Empty
  A := Empty
  O := O
  boundary := ∅
  src := Empty.elim
  tgt := Empty.elim
  inMark := Empty.elim
  outMark := Empty.elim
  positive := Empty.elim
  dartEnd d := isEmptyElim d
  dartEnd_eq d := isEmptyElim d
  valence m := Empty.elim m
  rot := Equiv.refl _
  rot_end _ := rfl
  rot_ne d := isEmptyElim d
  rot_crossing c := Empty.elim c
  planar := by simp
  outer d := isEmptyElim d

section Helpers

variable {k : Type u} [Field k] {σ : Type} [IsEmpty σ] {wt : σ → ℤ} {δ : ℤ}
  {w : MvPolynomial σ k}

omit [IsEmpty σ] in
theorem restrict_toLin'_zero {ι : Type} [Fintype ι] [DecidableEq ι] :
    (Matrix.toLin' (0 : Matrix ι ι (MvPolynomial σ k))).restrictScalars k = 0 := by
  ext x : 1; simp

omit [IsEmpty σ] in
/-- With `d = D = 0` the cohomology is the graded part itself. -/
theorem finrank_homologyPiece_of_zero
    (C : FactorizationComplex (weightedHomogeneousSubmodule k wt) δ w) (hd : C.d = 0)
    (hD : C.D = 0) (i : ℤ) (e : ZMod 2) (j : ℤ) :
    Module.finrank k (C.homologyPiece i e j) = Module.finrank k (C.gradedPart i e j) := by
  have hN : C.gradedPart i e j ⊓ LinearMap.ker ((Matrix.toLin' C.d).restrictScalars k) ⊓
      ((C.gradedPart (i + 1) (e + 1) (j - δ)).map
        ((Matrix.toLin' C.d).restrictScalars k)).comap
        ((Matrix.toLin' C.D).restrictScalars k) = C.gradedPart i e j := by
    rw [hd, hD, restrict_toLin'_zero]; simp
  rw [← (LinearEquiv.ofEq _ _ hN).finrank_eq]
  refine (Submodule.quotEquivOfEqBot _ ?_).finrank_eq
  rw [hd, hD, restrict_toLin'_zero]; simp

theorem eq_zero_of_mem_ne {m : ℤ} (hm : m ≠ 0) {p : MvPolynomial σ k}
    (hp : p ∈ weightedHomogeneousSubmodule k wt m) : p = 0 := by
  by_contra h
  have h0 : p.coeff 0 ≠ 0 := fun h0 => h (by rw [p.eq_C_of_isEmpty, h0, map_zero])
  exact hm ((mem_weightedHomogeneousSubmodule _ _ _ _).1 hp h0 ▸ map_zero _)

/-- Over a ring with no variables the graded part has one dimension per basis vector of the right
degrees. -/
theorem finrank_gradedPart_of_isEmpty
    (C : FactorizationComplex (weightedHomogeneousSubmodule k wt) δ w) (i : ℤ) (e : ZMod 2)
    (j : ℤ) : Module.finrank k (C.gradedPart i e j) =
      Fintype.card {b // C.hdeg b = i ∧ C.parity b = e ∧ C.deg b = j} := by
  classical
  let f : C.gradedPart i e j →ₗ[k] ({b // C.hdeg b = i ∧ C.parity b = e ∧ C.deg b = j} → k) :=
    { toFun := fun x b => (x.1 b.1).coeff 0
      map_add' := fun x y => by ext b; simp
      map_smul' := fun c x => by ext b; simp }
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      apply Subtype.ext; funext b
      have hx := Submodule.mem_pi.1 x.2 b (Set.mem_univ b)
      have hy := Submodule.mem_pi.1 y.2 b (Set.mem_univ b)
      by_cases hb : C.hdeg b = i ∧ C.parity b = e
      · rw [if_pos hb] at hx hy
        by_cases hdb : C.deg b = j
        · rw [(x.1 b).eq_C_of_isEmpty, (y.1 b).eq_C_of_isEmpty]
          exact congrArg MvPolynomial.C (congrFun hxy ⟨b, hb.1, hb.2, hdb⟩)
        · rw [eq_zero_of_mem_ne (sub_ne_zero.2 (Ne.symm hdb)) hx,
            eq_zero_of_mem_ne (sub_ne_zero.2 (Ne.symm hdb)) hy]
      · rw [if_neg hb] at hx hy
        rw [(Submodule.mem_bot k).1 hx, (Submodule.mem_bot k).1 hy]
    · intro y
      refine ⟨⟨fun b => if h : C.hdeg b = i ∧ C.parity b = e ∧ C.deg b = j then
        MvPolynomial.C (y ⟨b, h⟩) else 0, Submodule.mem_pi.2 fun b _ => ?_⟩, ?_⟩
      · by_cases h : C.hdeg b = i ∧ C.parity b = e ∧ C.deg b = j
        · rw [dif_pos h, if_pos ⟨h.1, h.2.1⟩, h.2.2, sub_self]
          exact isWeightedHomogeneous_C _ _
        · rw [dif_neg h]; exact zero_mem _
      · funext b
        simp [f, b.2]
  exact (LinearEquiv.ofBijective f hf).finrank_eq.trans (Module.finrank_fintype_fun_eq_card k)

/-- With `d = D = 0`, concentrated in cohomological degree `0`, `dim H^{i,j}` (both parities)
counts the basis vectors of internal degree `j` when `i = 0`. -/
theorem finrank_homology_pair_of_zero
    (C : FactorizationComplex (weightedHomogeneousSubmodule k wt) δ w) (hd : C.d = 0)
    (hD : C.D = 0) (hh : ∀ b, C.hdeg b = 0) (i j : ℤ) :
    Module.finrank k (C.homologyPiece i 0 j × C.homologyPiece i 1 j) =
      if i = 0 then Fintype.card {b // C.deg b = j} else 0 := by
  classical
  rw [Module.finrank_prod, finrank_homologyPiece_of_zero C hd hD,
    finrank_homologyPiece_of_zero C hd hD, finrank_gradedPart_of_isEmpty,
    finrank_gradedPart_of_isEmpty]
  split_ifs with hi
  · subst hi
    simp only [Fintype.card_subtype, Finset.card_filter, hh, true_and, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (C.parity b) with h | h <;>
      simp [h]
  · have e : ∀ s : ZMod 2, Fintype.card {b // C.hdeg b = i ∧ C.parity b = s ∧ C.deg b = j} = 0 :=
      fun s => Fintype.card_eq_zero_iff.2 ⟨fun b => hi (b.2.1 ▸ hh b.1)⟩
    rw [e, e]

/-- With `d = D = 0`, concentrated in cohomological degree `0`, the Poincaré polynomial is
`∑_b t⁰ q^{deg b}`. -/
theorem poincarePolynomial_of_zero
    (C : FactorizationComplex (weightedHomogeneousSubmodule k wt) δ w) (hd : C.d = 0)
    (hD : C.D = 0) (hh : ∀ b, C.hdeg b = 0) :
    KhovanovRozansky.poincarePolynomial
        (fun i j => Module.finrank k (C.homologyPiece i 0 j × C.homologyPiece i 1 j)) =
      ∑ b, AddMonoidAlgebra.single ((0 : ℤ), C.deg b) (1 : ℤ) := by
  classical
  simp only [finrank_homology_pair_of_zero C hd hD hh]
  unfold KhovanovRozansky.poincarePolynomial
  rw [finsum_eq_single _ (0 : ℤ) fun i hi => by simp [hi]]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.univ.image C.deg) fun j hj => by
    by_contra h
    apply hj
    have : Fintype.card {b // C.deg b = j} = 0 :=
      Fintype.card_eq_zero_iff.2 ⟨fun b => h (Finset.mem_image.2 ⟨b.1, Finset.mem_univ _, b.2⟩)⟩
    simp [this]]
  rw [Finset.sum_comp (fun j => AddMonoidAlgebra.single ((0 : ℤ), j) (1 : ℤ)) C.deg]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Fintype.card_subtype, AddMonoidAlgebra.smul_single]

end Helpers

section Facts

variable (k : Type u) [Field k] (n : ℕ)

theorem empty_facts (E : (onlyCircles Empty).CrossingData k n) :
    ∃ e : ((onlyCircles Empty).krComplex k n E).ι, (∀ b, b = e) ∧
      ((onlyCircles Empty).krComplex k n E).hdeg e = 0 ∧
      ((onlyCircles Empty).krComplex k n E).deg e = 0 ∧
      ((onlyCircles Empty).krComplex k n E).d = 0 ∧
      ((onlyCircles Empty).krComplex k n E).D = 0 := by
  have hl : (Finset.univ : Finset ((onlyCircles Empty).C ⊕ (onlyCircles Empty).A ⊕
      (onlyCircles Empty).O)).toList = [] := Finset.toList_eq_nil.2 Finset.univ_eq_empty
  unfold MarkedDiagram.krComplex
  rw [hl]
  exact ⟨(), fun _ => rfl, rfl, rfl, rfl, rfl⟩

theorem circle_facts (E : (onlyCircles Unit).CrossingData k n) :
    ((onlyCircles Unit).krComplex k n E).d = 0 ∧ ((onlyCircles Unit).krComplex k n E).D = 0 ∧
      (∀ b, ((onlyCircles Unit).krComplex k n E).hdeg b = 0) ∧
      ∑ b, AddMonoidAlgebra.single ((0 : ℤ), ((onlyCircles Unit).krComplex k n E).deg b) (1 : ℤ) =
        ∑ a ∈ Finset.range n, AddMonoidAlgebra.single ((0 : ℤ), 2 * (a : ℤ) + 1 - n) (1 : ℤ) := by
  have hl : (Finset.univ : Finset ((onlyCircles Unit).C ⊕ (onlyCircles Unit).A ⊕
      (onlyCircles Unit).O)).toList = [.inr (.inr ())] := by
    rw [show (Finset.univ : Finset ((onlyCircles Unit).C ⊕ (onlyCircles Unit).A ⊕
        (onlyCircles Unit).O)) = {.inr (.inr ())} by
      ext x; rcases x with x | x | x
      · exact x.elim
      · exact x.elim
      · simp, Finset.toList_singleton]
  unfold MarkedDiagram.krComplex
  rw [hl]
  refine ⟨?_, ?_, fun _ => rfl, ?_⟩
  · refine Matrix.ext fun i j => ?_
    simp [Matrix.zero_apply, FactorizationComplex.tensorList, FactorizationComplex.tensor,
      FactorizationComplex.congrPotential, FactorizationComplex.ofFactorization,
      GradedFactorization.tensor, FreeFactorization.tensor, GradedFactorization.congrPotential,
      FreeFactorization.congrPotential, KhovanovRozansky.circleFactorization,
      GradedFactorization.tensorList, FreeFactorization.tensorList]
    rfl
  · refine Matrix.ext fun i j => ?_
    simp [Matrix.zero_apply, FactorizationComplex.tensorList, FactorizationComplex.tensor,
      FactorizationComplex.congrPotential, FactorizationComplex.ofFactorization]
    rfl
  · change ∑ b : Fin n × Unit, AddMonoidAlgebra.single ((0 : ℤ), 2 * ((b.1 : ℕ) : ℤ) + 1 - n + 0)
      (1 : ℤ) = _
    rw [Fintype.sum_prod_type]
    simp only [add_zero, Finset.univ_unique, Finset.sum_singleton]
    exact Fin.sum_univ_eq_sum_range
      (fun a => AddMonoidAlgebra.single ((0 : ℤ), 2 * (a : ℤ) + 1 - n) (1 : ℤ)) n

end Facts

section Polynomial

variable (k : Type u) [Field k] [CharZero k] (n : ℕ) [NeZero n]

/-- The empty link has `h_n(∅) = 1`: `H_n(∅)` is `k` in bidegree `(0, 0)`. -/
theorem krPolynomial_empty (E : (onlyCircles Empty).CrossingData k n) :
    (onlyCircles Empty).krPolynomial k n E = AddMonoidAlgebra.single ((0 : ℤ), (0 : ℤ)) 1 := by
  obtain ⟨e, he, hh, hg, hd, hD⟩ := empty_facts k n E
  unfold MarkedDiagram.krPolynomial
  rw [poincarePolynomial_of_zero _ hd hD fun b => by rw [he b]; exact hh,
    Finset.sum_eq_single e (fun b _ hb => (hb (he b)).elim) (by simp), hg]

/-- The markless unknot has `h_n(O) = ∑_{a < n} t⁰ q^{2a+1-n} = [n]`: the cohomology of `ℂP^{n-1}`
shifted to be symmetric, all in cohomological degree `0`, and in the odd `ℤ/2`-degree. -/
theorem krPolynomial_circle (E : (onlyCircles Unit).CrossingData k n) :
    (onlyCircles Unit).krPolynomial k n E =
      ∑ a ∈ Finset.range n, AddMonoidAlgebra.single ((0 : ℤ), 2 * (a : ℤ) + 1 - n) (1 : ℤ) := by
  obtain ⟨hd, hD, hh, hs⟩ := circle_facts k n E
  unfold MarkedDiagram.krPolynomial
  rw [poincarePolynomial_of_zero _ hd hD hh, hs]

/-- The unknot at `n = 2` (the `sl(2)` case): `h₂(O) = q⁻¹ + q`. -/
theorem krPolynomial_circle_two (E : (onlyCircles Unit).CrossingData k 2) :
    (onlyCircles Unit).krPolynomial k 2 E =
      AddMonoidAlgebra.single ((0 : ℤ), (-1 : ℤ)) 1 +
        AddMonoidAlgebra.single ((0 : ℤ), (1 : ℤ)) 1 := by
  rw [krPolynomial_circle]
  simp [Finset.sum_range_succ]

/-- Every coefficient of `h_n(D)` is a dimension, hence `≥ 0`: there are no signs (unlike the
Euler characteristic `P_n = h_n(t = -1)`). -/
theorem krPolynomial_coeff_nonneg (D : MarkedDiagram) (E : D.CrossingData k n) (x : ℤ × ℤ) :
    0 ≤ (D.krPolynomial k n E).coeff x := by
  classical
  unfold MarkedDiagram.krPolynomial KhovanovRozansky.poincarePolynomial
  have hsingle : ∀ (y : ℤ × ℤ) (c : ℕ) (x : ℤ × ℤ),
      0 ≤ (AddMonoidAlgebra.single y (c : ℤ)).coeff x := by
    intro y c x
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> positivity
  have hadd : ∀ p q : AddMonoidAlgebra ℤ (ℤ × ℤ), (∀ x, 0 ≤ p.coeff x) →
      (∀ x, 0 ≤ q.coeff x) → ∀ x, 0 ≤ (p + q).coeff x := fun p q hp hq x => by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact add_nonneg (hp x) (hq x)
  refine finsum_induction (fun p : AddMonoidAlgebra ℤ (ℤ × ℤ) => ∀ x, 0 ≤ p.coeff x)
    (fun x => by simp) hadd (fun i => ?_) x
  exact finsum_induction (fun p : AddMonoidAlgebra ℤ (ℤ × ℤ) => ∀ x, 0 ≤ p.coeff x)
    (fun x => by simp) hadd (fun j => hsingle _ _)

end Polynomial

end MarkedDiagram.KRPolynomialSanity
