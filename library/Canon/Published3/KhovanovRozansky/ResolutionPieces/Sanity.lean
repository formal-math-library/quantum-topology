/-
Tests for the pieces of the factorization of a resolution.
-/
import Canon.Published3.KhovanovRozansky.ResolutionPieces
import Canon.Lemmas.KhovanovRozansky.TwoValues
import Canon.Lemmas.MatrixFactorization.TensorUnit
import Canon.MatrixFactorization.Functors
import Canon.MatrixFactorization.Tensor.Sanity

/-!
# Tests for the pieces of the factorization of a resolution

The pairs of a resolved crossing are computed for `n = 2`, and the factorizations of the two
resolutions are isomorphic to those that the library gives by matrices. Tensor products are counted
on bases, and the factorization of a resolution is compared with that of a closed graph. A circle
splits into two lines for `n = 2`, and these are not isomorphic.
-/

namespace Published3.KhovanovRozansky.ResolutionPiecesSanity

open CategoryTheory MatrixFactorization _root_.KhovanovRozansky

section Pairs

variable {A : Type*} [CommRing A]

/-- Value. The pairs of the oriented resolution for `n = 2`. -/
theorem crossingPairs_two_false (x₁ x₂ x₃ x₄ : A) :
    crossingPairs 2 false x₁ x₂ x₃ x₄ =
      ![(x₁ ^ 2 + x₁ * x₄ + x₄ ^ 2, x₁ - x₄), (x₂ ^ 2 + x₂ * x₃ + x₃ ^ 2, x₂ - x₃)] := by
  simp [crossingPairs, arcPoly_two]

/-- Value. The pairs of the resolution with a wide edge for `n = 2`. -/
theorem crossingPairs_two_true (x₁ x₂ x₃ x₄ : A) :
    crossingPairs 2 true x₁ x₂ x₃ x₄ =
      ![((x₁ + x₂) ^ 2 + (x₁ + x₂) * (x₃ + x₄) + (x₃ + x₄) ^ 2 - 3 * (x₁ * x₂),
          x₁ + x₂ - x₃ - x₄),
        (-3 * (x₃ + x₄), x₁ * x₂ - x₃ * x₄)] := by
  simp [crossingPairs, wideEdgeU₁_two, wideEdgeU₂_two]

/-- Example. If each strand keeps its value along its arc, the second entries of the oriented
resolution vanish. Here the values are `1` and `2`. -/
theorem crossingPairs_arcs :
    crossingPairs 2 false (1 : ℤ) 2 2 1 = ![(3, 0), (12, 0)] := by
  rw [crossingPairs_two_false]
  norm_num

/-- Non-example. The arcs of the oriented resolution do not cross: with the incoming values
exchanged the second entries are not zero. For the wide edge they are still zero. -/
theorem crossingPairs_exchanged :
    crossingPairs 2 false (1 : ℤ) 2 1 2 = ![(7, -1), (7, 1)] ∧
      crossingPairs 2 true (1 : ℤ) 2 1 2 = ![(21, 0), (-9, 0)] := by
  rw [crossingPairs_two_false, crossingPairs_two_true]
  norm_num

end Pairs

section Crossing

variable {ι : Type} (n : ℕ) (i₁ i₂ i₃ i₄ : ι)

/-- Property. The factorization of the oriented resolution of a crossing is the one given by the
matrices `P₀`, `P₁`. -/
theorem nonempty_resolutionZero_iso :
    Nonempty (resolutionZero n i₁ i₂ i₃ i₄ ≅ crossingFactorization n false i₁ i₂ i₃ i₄) := by
  refine nonempty_ofMatrix_iso_koszul_tensor_koszul_of_eq n _ _ _ _ _ _ _ _ _ _
    (crossingPairs_potential n false _ _ _ _) _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
  · simp only [crossingDegree, cond_false, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring_nf
  · simp only [crossingDegree, cond_false, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring_nf
  · simp [resolutionZeroMatrices, crossingPairs]
  · simp [resolutionZeroMatrices, crossingPairs]

/-- Property. The factorization of a wide edge is the one given by the matrices `Q₁`, `Q₂`. -/
theorem nonempty_resolutionOne_iso :
    Nonempty (resolutionOne n i₁ i₂ i₃ i₄ ≅ crossingFactorization n true i₁ i₂ i₃ i₄) := by
  have h := hasDegree_crossingPairs n true i₁ i₂ i₃ i₄
  obtain ⟨e⟩ := nonempty_ofMatrix_iso_koszul_tensor_koszul_of_eq n _ _ _ _ _ _ (h 0).1 (h 0).2
    (h 1).1 (h 1).2 (crossingPairs_potential n true _ _ _ _) _ _
    (resolutionOneMatrices n (MvPolynomial.X i₁) (MvPolynomial.X i₂) (MvPolynomial.X i₃)
      (MvPolynomial.X i₄)).1
    (resolutionOneMatrices n (MvPolynomial.X i₁) (MvPolynomial.X i₂) (MvPolynomial.X i₃)
      (MvPolynomial.X i₄)).2
    (hasDegree_resolutionOneMatrices_fst n _ _ _ _) (hasDegree_resolutionOneMatrices_snd n _ _ _ _)
    ((resolutionOneMatrices_snd_mul_fst n _ _ _ _).trans (by ring_nf))
    ((resolutionOneMatrices_fst_mul_snd n _ _ _ _).trans (by ring_nf)) (by
      simp only [crossingDegree, cond_true, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring_nf) (by
      simp only [crossingDegree, cond_true, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring_nf) (by
      simp [resolutionOneMatrices, crossingPairs]
      ring) (by
      simp [resolutionOneMatrices, crossingPairs])
  exact ⟨(gradingShiftFunctor ι n _ (-1)).mapIso e⟩

/-- Value. The two even basis elements of the factorization of a wide edge have the degrees `-1` and
`3 - 2 n`, the two odd ones `2 - n` and `-n`. -/
theorem deg_crossingFactorization_true :
    (crossingFactorization n true i₁ i₂ i₃ i₄).deg ((0, 0) : Fin 2 × Fin 2) = -1 ∧
      (crossingFactorization n true i₁ i₂ i₃ i₄).deg ((1, 1) : Fin 2 × Fin 2) = 3 - 2 * n ∧
      (crossingFactorization n true i₁ i₂ i₃ i₄).deg ((0, 1) : Fin 2 × Fin 2) = 2 - n ∧
      (crossingFactorization n true i₁ i₂ i₃ i₄).deg ((1, 0) : Fin 2 × Fin 2) = -n := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · change (n + 1 - 2 * n + (n + 1 - (2 * n - 2)) + -1 : ℤ) = _
    ring
  · change (0 + (n + 1 - (2 * n - 2)) + -1 : ℤ) = _
    ring
  · change (n + 1 - 2 * n + 0 + -1 : ℤ) = _
    ring

/-- Value. The two even basis elements of the factorization of two arcs have the degrees `0` and
`2 - 2 n`, the two odd ones `1 - n`. -/
theorem deg_crossingFactorization_false :
    (crossingFactorization n false i₁ i₂ i₃ i₄).deg ((0, 0) : Fin 2 × Fin 2) = 0 ∧
      (crossingFactorization n false i₁ i₂ i₃ i₄).deg ((1, 1) : Fin 2 × Fin 2) = 2 - 2 * n ∧
      (crossingFactorization n false i₁ i₂ i₃ i₄).deg ((0, 1) : Fin 2 × Fin 2) = 1 - n ∧
      (crossingFactorization n false i₁ i₂ i₃ i₄).deg ((1, 0) : Fin 2 × Fin 2) = 1 - n := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · change (n + 1 - 2 * n + (n + 1 - 2 * n) : ℤ) = _
    ring
  · change (0 + (n + 1 - 2 * n) : ℤ) = _
    ring
  · change (n + 1 - 2 * n + 0 : ℤ) = _
    ring

theorem natCard_gen_crossingFactorization (wide : Bool) :
    Nat.card (crossingFactorization n wide i₁ i₂ i₃ i₄).Gen = 4 := by
  cases wide <;> exact (Nat.card_prod (Fin 2) (Fin 2)).trans (by simp)

end Crossing

section Tensor

variable {ι : Type} {n : ℕ}

/-- Value. The tensor product of the empty list has one basis element, which is even and of degree
`0`, and zero differential. -/
theorem tensorProduct_nil :
    Nat.card (tensorProduct (ι := ι) n []).Gen = 1 ∧
      (∀ g, (tensorProduct (ι := ι) n []).parity g = 0 ∧ (tensorProduct (ι := ι) n []).deg g = 0) ∧
      (tensorProduct (ι := ι) n []).d = 0 :=
  ⟨Nat.card_unique (α := Unit), fun _ => ⟨rfl, rfl⟩, rfl⟩

/-- Value. Over the rational numbers the empty product is the line in parity `0` and degree `0`. -/
theorem tensorProduct_nil_deg (g : (tensorProduct (ι := Empty) 2 []).Gen) :
    (tensorProduct (ι := Empty) 2 []).deg g = 0 :=
  rfl

/-- Property. The first factor is tensored with the product of the others. -/
theorem tensorProduct_cons (p : Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w)
    (l : List (Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w)) :
    tensorProduct n (p :: l) = p.2.tensor (tensorProduct n l) :=
  rfl

/-- Property. The tensor product of a list with one entry is isomorphic to that entry. -/
theorem tensorProduct_singleton {w : MvPolynomial ι ℚ} (M : GradedFactorization ι n w)
    (h : ([(⟨w, M⟩ : Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w)].map Sigma.fst).sum = w) :
    Nonempty ((tensorProduct n [⟨w, M⟩]).ofEq h ≅ M) :=
  ⟨GradedFactorization.tensorRightUnitor M h rfl⟩

/-- Property. The number of basis elements of a tensor product is the product of the numbers for the
factors. -/
theorem natCard_gen_tensorProduct
    (l : List (Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w)) :
    Nat.card (tensorProduct n l).Gen = (l.map fun p => Nat.card p.2.Gen).prod := by
  induction l with
  | nil => exact Nat.card_unique (α := Unit)
  | cons p l ih =>
    exact (Nat.card_prod p.2.Gen (tensorProduct n l).Gen).trans
      ((congrArg (Nat.card p.2.Gen * ·) ih).trans List.prod_cons.symm)

/-- Property. The factorization of a closed graph is the tensor product of its pieces, seen over the
rational numbers. -/
theorem factorization_eq_tensorProduct {M : Type} (Γ : ClosedGraph M)
    (h : ((Γ.pieces n).map Sigma.fst).sum = MvPolynomial.rename Empty.elim 0)
    (h' : Function.Injective (Empty.elim : Empty → M)) :
    Γ.factorization n = ((tensorProduct n (Γ.pieces n)).ofEq h).restrict Empty.elim h' :=
  rfl

end Tensor

section Resolution

variable {ι : Type} {n : ℕ}

/-- The tensor product of isomorphic factorizations. -/
theorem nonempty_tensor_iso {w₁ w₁' w₂ w₂' : MvPolynomial ι ℚ} {M : GradedFactorization ι n w₁}
    {M' : GradedFactorization ι n w₁'} {N : GradedFactorization ι n w₂}
    {N' : GradedFactorization ι n w₂'} (h₁ : w₁ = w₁') (h₂ : w₂ = w₂') (e₁ : M.ofEq h₁ ≅ M')
    (e₂ : N.ofEq h₂ ≅ N') :
    Nonempty ((M.tensor N).ofEq (congrArg₂ (· + ·) h₁ h₂) ≅ M'.tensor N') := by
  subst h₁ h₂
  exact ⟨⟨GradedFactorization.tensorMap e₁.hom e₂.hom, GradedFactorization.tensorMap e₁.inv e₂.inv,
    by
      refine (GradedFactorization.tensorMap_comp e₁.hom e₁.inv e₂.hom e₂.inv).symm.trans ?_
      rw [e₁.hom_inv_id, e₂.hom_inv_id]
      exact GradedFactorization.tensorMap_id M N,
    by
      refine (GradedFactorization.tensorMap_comp e₁.inv e₁.hom e₂.inv e₂.hom).symm.trans ?_
      rw [e₁.inv_hom_id, e₂.inv_hom_id]
      exact GradedFactorization.tensorMap_id M' N'⟩⟩

/-- The tensor product of two lists of isomorphic factorizations. -/
theorem nonempty_tensorProduct_iso
    {l l' : List (Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w)}
    (h : List.Forall₂ (fun P Q => ∃ h : P.1 = Q.1, Nonempty (P.2.ofEq h ≅ Q.2)) l l') :
    ∃ h : (l.map Sigma.fst).sum = (l'.map Sigma.fst).sum,
      Nonempty ((tensorProduct n l).ofEq h ≅ tensorProduct n l') := by
  induction h with
  | nil => exact ⟨rfl, ⟨Iso.refl _⟩⟩
  | cons hPQ _ ih =>
    obtain ⟨h₁, ⟨e₁⟩⟩ := hPQ
    obtain ⟨h₂, ⟨e₂⟩⟩ := ih
    exact ⟨congrArg₂ (· + ·) h₁ h₂, nonempty_tensor_iso h₁ h₂ e₁ e₂⟩

/-- Property. For a closed graph this is the factorization of the library, which is seen over the
rational numbers. -/
theorem nonempty_factorization_iso {M : Type} (Γ : ClosedGraph M)
    (h' : Function.Injective (Empty.elim : Empty → M)) : ∃ h, Nonempty (Γ.factorization n ≅
      ((resolutionFactorization n (fun _ => true) Γ.wide.get Γ.arcs Γ.loops).ofEq h).restrict
        Empty.elim h') := by
  have hsame (l : List (Σ w : MvPolynomial M ℚ, GradedFactorization M n w)) :
      List.Forall₂ (fun P Q => ∃ h : P.1 = Q.1, Nonempty (P.2.ofEq h ≅ Q.2)) l l :=
    List.forall₂_same.2 fun _ _ => ⟨rfl, ⟨Iso.refl _⟩⟩
  let F (t : Fin 4 → M) : Σ w : MvPolynomial M ℚ, GradedFactorization M n w :=
    ⟨_, crossingFactorization n true (t 0) (t 1) (t 2) (t 3)⟩
  have hF : List.ofFn (fun c => F (Γ.wide.get c)) = Γ.wide.map F :=
    List.map_ofFn.symm.trans (congrArg (List.map F) (List.ofFn_get Γ.wide))
  let l := List.ofFn (fun c => F (Γ.wide.get c)) ++
    Γ.arcs.map (fun a => ⟨_, arcFactorizationB n a.1 a.2⟩) ++
    List.replicate Γ.loops ⟨0, loopFactor M n⟩
  obtain ⟨h, ⟨e⟩⟩ := nonempty_tensorProduct_iso (n := n) (l := Γ.pieces n) (l' := l) (by
    refine List.rel_append (List.rel_append ?_ (hsame _)) (hsame _)
    rw [hF, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact List.forall₂_same.2 fun t _ => ⟨rfl, nonempty_resolutionOne_iso n _ _ _ _⟩)
  have h₁ : (l.map Sigma.fst).sum = MvPolynomial.rename Empty.elim 0 :=
    h.symm.trans ((Γ.sum_pieces n).trans (map_zero (MvPolynomial.rename Empty.elim)).symm)
  refine ⟨Eq.trans ?_ h₁, ⟨(restrictFunctor _ h' n 0).mapIso ((ofEqFunctor h₁).mapIso e)⟩⟩
  simp [l, F, List.sum_ofFn, Function.comp_def]

/-- Property. A resolved crossing has four basis elements, an arc has two, and a loop without marks
has `n`; those of the factorization of a resolution are their products. -/
theorem natCard_gen_resolutionFactorization {k : ℕ} (wide : Fin k → Bool) (x : Fin k → Fin 4 → ι)
    (arcs : List (ι × ι)) (m : ℕ) :
    Nat.card (resolutionFactorization n wide x arcs m).Gen = 4 ^ k * 2 ^ arcs.length * n ^ m := by
  have h₂ (a : ι × ι) : Nat.card (arcFactorizationB n a.1 a.2).Gen = 2 :=
    Nat.card_eq_fintype_card (α := Fin 2)
  have h₃ : Nat.card (loopFactor ι n).Gen = n :=
    (Nat.card_eq_fintype_card (α := Fin n)).trans (Fintype.card_fin n)
  refine (natCard_gen_tensorProduct _).trans ?_
  simp [Function.comp_def, natCard_gen_crossingFactorization, h₂, h₃, mul_assoc]

/-- Value. The factorization of a single loop without marks is `A⟨1⟩`. -/
theorem nonempty_resolutionFactorization_loop_iso (h) :
    Nonempty ((resolutionFactorization n Fin.elim0 Fin.elim0 [] 1).ofEq h ≅ loopFactor ι n) :=
  tensorProduct_singleton (loopFactor ι n) (add_zero 0)

end Resolution

section Circle

variable {ι : Type}

/-- Value. For `n = 2` both summands of a circle are odd, and their degrees are `-1` and `1`. -/
theorem circleSummand_two (g : Unit) :
    (circleSummand ι 2 0).parity g = 1 ∧ (circleSummand ι 2 0).deg g = -1 ∧
      (circleSummand ι 2 1).parity g = 1 ∧ (circleSummand ι 2 1).deg g = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Property. The decomposition takes `Xⁱ` to the generator of the summand `i`. -/
theorem circleSplitting_hom (n : ℕ) (i : Fin n) :
    (circleSplitting ι n).hom.1 (Finsupp.single i 1 : Fin n →₀ MvPolynomial ι ℚ) =
      (DFinsupp.single i (Finsupp.single () 1 : Unit →₀ MvPolynomial ι ℚ) :
        Π₀ _ : Fin n, Unit →₀ MvPolynomial ι ℚ) := by
  have h := (loopFactor ι n).basis.constr_basis ℕ
    (fun i => (DFinsupp.single i (Finsupp.single () 1 : Unit →₀ MvPolynomial ι ℚ) :
      Π₀ _ : Fin n, Unit →₀ MvPolynomial ι ℚ)) i
  rw [show (loopFactor ι n).basis i = (Finsupp.single i 1 : Fin n →₀ MvPolynomial ι ℚ) from
    congrFun Finsupp.coe_basisSingleOne i] at h
  exact h

/-- Value. For `n = 2`, over the rational numbers, `X` goes to the generator of the second
summand. -/
theorem circleSplitting_two :
    (circleSplitting Empty 2).hom.1 (Finsupp.single 1 1 : Fin 2 →₀ MvPolynomial Empty ℚ) =
      (DFinsupp.single 1 (Finsupp.single () 1 : Unit →₀ MvPolynomial Empty ℚ) :
        Π₀ _ : Fin 2, Unit →₀ MvPolynomial Empty ℚ) :=
  circleSplitting_hom 2 1

/-- Non-example. The two summands for `n = 2` are not isomorphic: their generators have different
degrees. -/
theorem isEmpty_circleSummand_iso :
    IsEmpty (circleSummand Empty 2 0 ≅ circleSummand Empty 2 1) := by
  refine ⟨fun e => ?_⟩
  have hdeg : HasDegree ((circleSummand Empty 2 1).basis.repr
      (e.hom.1 ((circleSummand Empty 2 0).basis ())) ()) (-1 + 0 - 1) := (e.hom.2.1 () ()).2
  have hz : (circleSummand Empty 2 1).basis.repr
      (e.hom.1 ((circleSummand Empty 2 0).basis ())) () = 0 := by
    ext d
    by_contra hd
    have h := hdeg hd
    rw [Subsingleton.elim d 0] at h
    simp at h
  have hz' : e.hom.1 ((circleSummand Empty 2 0).basis ()) = 0 :=
    (circleSummand Empty 2 1).basis.repr.map_eq_zero_iff.1 (Finsupp.ext fun _ => hz)
  have hid : e.inv.1 (e.hom.1 ((circleSummand Empty 2 0).basis ())) =
      (circleSummand Empty 2 0).basis () :=
    LinearMap.congr_fun (congrArg Subtype.val e.hom_inv_id) _
  rw [hz', map_zero] at hid
  exact (circleSummand Empty 2 0).basis.ne_zero () hid.symm

/-- Value. For `n = 1` there is one summand, of degree `0`. -/
theorem circleSummand_one (i : Fin 1) (g : Unit) : (circleSummand ι 1 i).deg g = 0 := by
  fin_cases i
  rfl

end Circle

end Published3.KhovanovRozansky.ResolutionPiecesSanity
