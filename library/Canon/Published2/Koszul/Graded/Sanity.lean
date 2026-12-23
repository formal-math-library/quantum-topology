import Canon.MatrixFactorization.Koszul
import Canon.MatrixFactorization.Tensor
import Canon.Published2.Koszul.Graded

/-!
# Tests for graded Koszul factorizations
-/

namespace Published2.Koszul

open MatrixFactorization TensorProduct

variable {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ} {wt : ι → ℤ}

/-- For one pair `(a, b)` the differential is `(v₀, v₁) ↦ (b v₁, a v₀)` in suitable bases. -/
theorem isKoszul_one_iff (M : GradedFactorization ι n w wt) (a b : MvPolynomial ι ℚ) :
    IsKoszul M ![a] ![b] ↔
      ∃ e : M.carrier ≃ₗ[MvPolynomial ι ℚ] MvPolynomial ι ℚ × MvPolynomial ι ℚ,
        (∀ g, (M.parity g = 0 → (e (M.basis g)).2 = 0) ∧
          (M.parity g = 1 → (e (M.basis g)).1 = 0)) ∧
          ∀ x, e (M.d x) = (b * (e x).2, a * (e x).1) :=
  Iff.rfl

/-- The modules of the Koszul factorization of two pairs, as powers of the ring. -/
private noncomputable def twoEquiv (R : Type) [CommRing R] :
    (((R ⊗[R] R) × (R ⊗[R] R)) × ((R ⊗[R] R) × (R ⊗[R] R))) ≃ₗ[R] (R × R) × (R × R) :=
  ((TensorProduct.lid R R).prodCongr (TensorProduct.lid R R)).prodCongr
    ((TensorProduct.lid R R).prodCongr (TensorProduct.lid R R))

private theorem twoEquiv_d {R : Type} [CommRing R] (a a' b b' : R)
    (x : ((R ⊗[R] R) × (R ⊗[R] R)) × ((R ⊗[R] R) × (R ⊗[R] R))) :
    twoEquiv R ((Duplex.koszulFactorization 2 ![a, a'] ![b, b']).d₁ x.2,
        (Duplex.koszulFactorization 2 ![a, a'] ![b, b']).d₀ x.1) =
      ((b' * (twoEquiv R x).2.1 + b * (twoEquiv R x).2.2,
          a * (twoEquiv R x).2.1 - a' * (twoEquiv R x).2.2),
        (a' * (twoEquiv R x).1.1 + b * (twoEquiv R x).1.2,
          a * (twoEquiv R x).1.1 - b' * (twoEquiv R x).1.2)) := by
  obtain ⟨⟨⟨p, q⟩, ⟨r, s⟩⟩, rfl⟩ := (twoEquiv R).symm.surjective x
  rw [LinearEquiv.apply_symm_apply]
  have h : (twoEquiv R).symm ((p, q), (r, s)) = ((1 ⊗ₜ p, 1 ⊗ₜ q), (1 ⊗ₜ r, 1 ⊗ₜ s)) := rfl
  rw [h]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · change TensorProduct.lid R R (map .id (b' • .id) (1 ⊗ₜ r) + map (b • .id) .id (1 ⊗ₜ s)) = _
    simp
  · change TensorProduct.lid R R (map (a • .id) .id (1 ⊗ₜ r) + -map .id (a' • .id) (1 ⊗ₜ s)) = _
    simp [sub_eq_add_neg]
  · change TensorProduct.lid R R (map .id (a' • .id) (1 ⊗ₜ p) + map (b • .id) .id (1 ⊗ₜ q)) = _
    simp
  · change TensorProduct.lid R R (map (a • .id) .id (1 ⊗ₜ p) + -map .id (b' • .id) (1 ⊗ₜ q)) = _
    simp [sub_eq_add_neg]

/-- For two pairs the differential is given by two matrices with two rows and two columns. -/
theorem isKoszul_two_iff (M : GradedFactorization ι n w wt) (a a' b b' : MvPolynomial ι ℚ) :
    IsKoszul M ![a, a'] ![b, b'] ↔
      ∃ e : M.carrier ≃ₗ[MvPolynomial ι ℚ]
          (MvPolynomial ι ℚ × MvPolynomial ι ℚ) × (MvPolynomial ι ℚ × MvPolynomial ι ℚ),
        (∀ g, (M.parity g = 0 → (e (M.basis g)).2 = 0) ∧
          (M.parity g = 1 → (e (M.basis g)).1 = 0)) ∧
          ∀ x, e (M.d x) =
            ((b' * (e x).2.1 + b * (e x).2.2, a * (e x).2.1 - a' * (e x).2.2),
              (a' * (e x).1.1 + b * (e x).1.2, a * (e x).1.1 - b' * (e x).1.2)) := by
  let E := (TensorProduct.lid (MvPolynomial ι ℚ) (MvPolynomial ι ℚ)).prodCongr
    (TensorProduct.lid (MvPolynomial ι ℚ) (MvPolynomial ι ℚ))
  constructor
  · rintro ⟨e, hp, hd⟩
    refine ⟨e.trans (E.prodCongr E), fun g => ⟨fun h => ?_, fun h => ?_⟩, fun x => ?_⟩
    · exact (congrArg E ((hp g).1 h)).trans (map_zero E)
    · exact (congrArg E ((hp g).2 h)).trans (map_zero E)
    · exact (congrArg (E.prodCongr E) (hd x)).trans (twoEquiv_d a a' b b' (e x))
  · rintro ⟨e, hp, hd⟩
    refine ⟨e.trans (E.prodCongr E).symm, fun g => ⟨fun h => ?_, fun h => ?_⟩, fun x => ?_⟩
    · exact (congrArg E.symm ((hp g).1 h)).trans (map_zero E.symm)
    · exact (congrArg E.symm ((hp g).2 h)).trans (map_zero E.symm)
    · refine (E.prodCongr E).injective (Eq.trans ?_
        (twoEquiv_d a a' b b' ((e.trans (E.prodCongr E).symm) x)).symm)
      have h1 : E.prodCongr E ((E.prodCongr E).symm (e (M.d x))) = e (M.d x) :=
        (E.prodCongr E).apply_symm_apply _
      have h2 : twoEquiv (MvPolynomial ι ℚ) ((e.trans (E.prodCongr E).symm) x) = e x :=
        (E.prodCongr E).apply_symm_apply _
      refine (h1.trans (hd x)).trans ?_
      rw [h2]

/-- The factorization `R → R → R` of two multiplications is a Koszul factorization. -/
theorem isKoszul_koszul (a b : MvPolynomial ι ℚ) (k : ℤ) (ha : HasDegree a k)
    (hb : HasDegree b (2 * (n + 1) - k)) : IsKoszul (koszul n a b k ha hb) ![a] ![b] := by
  refine ⟨LinearEquiv.finTwoArrow (MvPolynomial ι ℚ) (MvPolynomial ι ℚ), fun (g : Fin 2) => ?_,
    fun (x : Fin 2 → MvPolynomial ι ℚ) => ?_⟩
  · change ((if g = 0 then (0 : ZMod 2) else 1) = 0 →
        Pi.basisFun (MvPolynomial ι ℚ) (Fin 2) g 1 = 0) ∧
      ((if g = 0 then (0 : ZMod 2) else 1) = 1 → Pi.basisFun (MvPolynomial ι ℚ) (Fin 2) g 0 = 0)
    fin_cases g <;> simp [show (0 : ZMod 2) ≠ 1 by decide, show (1 : ZMod 2) ≠ 0 by decide]
  · change (Matrix.toLin' !![0, b; a, 0] x 0, Matrix.toLin' !![0, b; a, 0] x 1) =
      (b * x 1, a * x 0)
    simp [Matrix.vecHead, Matrix.vecTail]

/-- The differential of the tensor product of two factorizations of rank one, in coordinates. -/
private theorem exists_tensorEquiv {R : Type} [CommRing R] (a a' b b' : R)
    (s : (Fin 2 → R) →ₗ[R] Fin 2 → R) (hs : ∀ x, s x = ![x 0, -x 1]) :
    ∃ e : ((Fin 2 → R) ⊗[R] (Fin 2 → R)) ≃ₗ[R] (R × R) × (R × R),
      (∀ x y, e (x ⊗ₜ y) = ((x 0 * y 0, x 1 * y 1), (x 0 * y 1, x 1 * y 0))) ∧
        ∀ x, e (map (Matrix.toLin' !![0, b; a, 0]) .id x +
            map s (Matrix.toLin' !![0, b'; a', 0]) x) =
          ((b' * (e x).2.1 + b * (e x).2.2, a * (e x).2.1 - a' * (e x).2.2),
            (a' * (e x).1.1 + b * (e x).1.2, a * (e x).1.1 - b' * (e x).1.2)) := by
  let r : (Fin 2 × Fin 2 → R) ≃ₗ[R] (R × R) × (R × R) :=
    { toFun x := ((x (0, 0), x (1, 1)), (x (0, 1), x (1, 0)))
      invFun y g := if g.1 = 0 then (if g.2 = 0 then y.1.1 else y.2.1) else
        if g.2 = 0 then y.2.2 else y.1.2
      map_add' x y := rfl
      map_smul' r x := rfl
      left_inv x := by
        funext ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> rfl
      right_inv y := rfl }
  let e := ((Pi.basisFun R (Fin 2)).tensorProduct (Pi.basisFun R (Fin 2))).equivFun.trans r
  have he (x y : Fin 2 → R) : e (x ⊗ₜ y) = ((x 0 * y 0, x 1 * y 1), (x 0 * y 1, x 1 * y 0)) := by
    simp [e, r, mul_comm]
  refine ⟨e, he, fun x => ?_⟩
  induction x using TensorProduct.induction_on with
  | zero =>
    simp
    rfl
  | tmul x y =>
    rw [map_tmul, map_tmul, hs, map_add, he, he, he]
    ext <;> simp [Matrix.vecHead, Matrix.vecTail] <;> ring
  | add x y hx hy =>
    rw [(map _ _).map_add, (map _ _).map_add, add_add_add_comm, map_add, hx, hy, map_add]
    ext <;> simp <;> ring

/-- The tensor product of two such factorizations is the Koszul factorization of the two pairs. -/
theorem isKoszul_tensor (a a' b b' : MvPolynomial ι ℚ) (k k' : ℤ) (ha : HasDegree a k)
    (hb : HasDegree b (2 * (n + 1) - k)) (ha' : HasDegree a' k')
    (hb' : HasDegree b' (2 * (n + 1) - k')) :
    IsKoszul ((koszul n a b k ha hb).tensor (koszul n a' b' k' ha' hb')) ![a, a'] ![b, b'] := by
  have hs (x : Fin 2 → MvPolynomial ι ℚ) : (koszul n a b k ha hb).sign x = ![x 0, -x 1] := by
    have h := (koszul n a b k ha hb).repr_sign x
    funext i
    fin_cases i
    · exact (h (0 : Fin 2)).trans (by
        change ((paritySign 0 : ℤ) : MvPolynomial ι ℚ) * x 0 = x 0
        simp [paritySign])
    · exact (h (1 : Fin 2)).trans (by
        change ((paritySign 1 : ℤ) : MvPolynomial ι ℚ) * x 1 = -x 1
        simp [paritySign, show (1 : ZMod 2) ≠ 0 by decide])
  obtain ⟨e, he, hd⟩ := exists_tensorEquiv a a' b b' (koszul n a b k ha hb).sign hs
  refine (isKoszul_two_iff _ a a' b b').2 ⟨e, fun (g : Fin 2 × Fin 2) => ?_, hd⟩
  change ((if g.1 = 0 then (0 : ZMod 2) else 1) + (if g.2 = 0 then (0 : ZMod 2) else 1) = 0 →
      (e ((Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)).tensorProduct
        (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)) g)).2 = 0) ∧
      ((if g.1 = 0 then (0 : ZMod 2) else 1) + (if g.2 = 0 then (0 : ZMod 2) else 1) = 1 →
      (e ((Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)).tensorProduct
        (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)) g)).1 = 0)
  obtain ⟨i, j⟩ := g
  rw [Module.Basis.tensorProduct_apply, he]
  fin_cases i <;> fin_cases j <;> simp [show (0 : ZMod 2) ≠ 1 by decide,
    show (1 : ZMod 2) ≠ 0 by decide, show (1 : ZMod 2) + 1 = 0 by decide]

/-- The modules of a Koszul factorization are not zero. -/
private theorem nontrivial_koszulFactorization {R : Type} [CommRing R] [Nontrivial R] :
    ∀ {m : ℕ} (a b : Fin m → R), Nontrivial (Duplex.koszulFactorization m a b).X₀
  | 0, _, _ => ‹Nontrivial R›
  | 1, _, _ => ‹Nontrivial R›
  | m + 2, a, b => by
    let K := Duplex.koszulFactorization (m + 1) (fun i => a i.castSucc) fun i => b i.castSucc
    have : Nontrivial K.X₀ := nontrivial_koszulFactorization _ _
    have : Nontrivial (K.X₀ ⊗[R] R) := (TensorProduct.rid R K.X₀).toEquiv.nontrivial
    exact (inferInstance : Nontrivial ((K.X₀ ⊗[R] R) × (K.X₁ ⊗[R] R)))

/-- The Koszul factorization `{a, b}` has potential `∑ᵢ aᵢ bᵢ`. -/
theorem eq_sum_of_isKoszul {M : GradedFactorization ι n w wt} {m : ℕ}
    {a b : Fin m → MvPolynomial ι ℚ} (h : IsKoszul M a b) : w = ∑ i, a i * b i := by
  obtain ⟨e, -, hd⟩ := h
  obtain ⟨z, hz⟩ := @exists_ne _ (nontrivial_koszulFactorization a b) 0
  have hy : M.basis.repr (e.symm (z, 0)) ≠ 0 := fun h0 => hz (congrArg Prod.fst
    (((e.symm_apply_eq.1 (M.basis.repr.map_eq_zero_iff.1 h0))).trans (map_zero e)))
  obtain ⟨g, hg⟩ := Finsupp.ne_iff.1 hy
  have h1 : w • e.symm (z, 0) = (∑ i, a i * b i) • e.symm (z, 0) := by
    apply e.injective
    rw [← M.d_sq, hd, hd, map_smul, e.apply_symm_apply]
    exact Prod.ext (LinearMap.congr_fun (Duplex.koszulFactorization m a b).d₁_comp_d₀ z)
      (LinearMap.congr_fun (Duplex.koszulFactorization m a b).d₀_comp_d₁ 0)
  have h2 := DFunLike.congr_fun (congrArg M.basis.repr h1) g
  rw [map_smul, map_smul] at h2
  exact mul_right_cancel₀ hg h2

private theorem hasDegree_X : HasDegree (MvPolynomial.X () : MvPolynomial Unit ℚ) 2 :=
  MvPolynomial.isWeightedHomogeneous_X ℚ _ ()

private theorem hasDegree_X_sq :
    HasDegree (MvPolynomial.X () ^ 2 : MvPolynomial Unit ℚ) (2 * ((2 : ℕ) + 1) - 2) := by
  simpa [pow_two] using hasDegree_X.mul hasDegree_X

/-- The factorizations `{x, x²}` and `{x², x}` are not isomorphic. -/
theorem not_isKoszul_swap :
    ¬ IsKoszul (koszul 2 (MvPolynomial.X ()) (MvPolynomial.X () ^ 2) 2 hasDegree_X hasDegree_X_sq)
      ![MvPolynomial.X () ^ 2] ![MvPolynomial.X ()] := by
  rintro ⟨e, hp, hd⟩
  change (Fin 2 → MvPolynomial Unit ℚ) ≃ₗ[MvPolynomial Unit ℚ]
    MvPolynomial Unit ℚ × MvPolynomial Unit ℚ at e
  have h0 : (e (Pi.basisFun (MvPolynomial Unit ℚ) (Fin 2) 0)).2 = 0 := (hp (0 : Fin 2)).1 rfl
  have h1 : e (Matrix.toLin' !![0, MvPolynomial.X () ^ 2; MvPolynomial.X (), 0]
      (Pi.basisFun (MvPolynomial Unit ℚ) (Fin 2) 0)) =
      (MvPolynomial.X () * (e (Pi.basisFun (MvPolynomial Unit ℚ) (Fin 2) 0)).2,
        MvPolynomial.X () ^ 2 * (e (Pi.basisFun (MvPolynomial Unit ℚ) (Fin 2) 0)).1) := hd _
  have h2 : Matrix.toLin' !![0, MvPolynomial.X () ^ 2; MvPolynomial.X (), 0]
      (Pi.basisFun (MvPolynomial Unit ℚ) (Fin 2) 0) =
      (MvPolynomial.X () : MvPolynomial Unit ℚ) • Pi.basisFun (MvPolynomial Unit ℚ) (Fin 2) 1 := by
    funext i
    fin_cases i <;> simp
  rw [h2, map_smul] at h1
  have h3 : (e (Pi.basisFun (MvPolynomial Unit ℚ) (Fin 2) 1)).2 =
      MvPolynomial.X () * (e (Pi.basisFun (MvPolynomial Unit ℚ) (Fin 2) 0)).1 := by
    refine mul_left_cancel₀ (MvPolynomial.X_ne_zero ()) ((congrArg Prod.snd h1).trans ?_)
    ring
  have h4 := congrArg Prod.snd (e.apply_symm_apply (0, 1))
  rw [← (Pi.basisFun (MvPolynomial Unit ℚ) (Fin 2)).sum_repr (e.symm (0, 1))] at h4
  simp only [Fin.sum_univ_two, map_add, map_smul, Prod.snd_add, Prod.smul_snd, h0, h3] at h4
  have h5 := congrArg MvPolynomial.constantCoeff h4
  simp at h5

end Published2.Koszul
