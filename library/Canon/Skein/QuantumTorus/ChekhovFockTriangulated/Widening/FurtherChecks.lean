import Canon.Skein.QuantumTorus.ChekhovFockTriangulated
import Canon.Skein.QuantumTorus.ChekhovFockTriangulated.Sanity

noncomputable section

namespace ChekhovFockTriangulatedFurtherChecks

open Set CombinatorialTriangulation LinearMap.BilinForm ChekhovFockTriangulatedSanity

variable {R : Type*} [CommRing R] (Δ : CombinatorialTriangulation)

section EdgeMonomial

open Classical

/-- `facesForm` on two side generators: `τ` of the sides on one face, `0` across faces. -/
theorem facesForm_single (T T' : Δ.Face) (a b : Fin 3) :
    Δ.facesForm (Pi.single (T, a) 1) (Pi.single (T', b) 1) =
      if T = T' then triangleAlgebraForm (Pi.single a 1) (Pi.single b 1) else 0 := by
  have hf : ∀ (T'' U : Δ.Face) (c : Fin 3),
      LinearMap.funLeft ℤ ℤ (fun i : Fin 3 => (T'', i)) (Pi.single (U, c) 1) =
        if T'' = U then Pi.single c 1 else 0 := fun T'' U c => by
    ext i
    by_cases h : T'' = U
    · subst h; simp [LinearMap.funLeft_apply, Pi.single_apply]
    · simp [LinearMap.funLeft_apply, h]
  simp only [facesForm, LinearMap.sum_apply, LinearMap.compl₁₂_apply, hf]
  rw [Finset.sum_eq_single T (fun T'' _ h => by simp [h]) (fun h => absurd (Finset.mem_univ T) h)]
  by_cases h : T = T' <;> simp [h]

/-- Boundary: an edge `e` carried by the one side `a` of the face `T` is `X_e = X_{Ta}`.
Catalogue: qt-def-chekhov-fock-algebra-of-a-triangulated-punctured-bordered-su. -/
theorem edgeMonomial_boundary (q : Rˣ) (e : Δ.Edge) (T : Δ.Face) (a : Fin 3)
    (h : ∀ (T' : Δ.Face) (a' : Fin 3), Δ.side T' a' = e ↔ (T', a') = (T, a)) :
    Δ.edgeMonomial R q e 1 = QuantumTorus.monomial R q Δ.facesForm (Pi.single (T, a) 1) := by
  rw [edgeMonomial]
  congr 1
  ext ⟨T', a'⟩
  simp only [LinearMap.funLeft_apply, Function.uncurry_apply_pair, Pi.single_apply, h]

/-- Two faces: an edge `e` carried by the side `a` of `T` and the side `b` of another face `T'` is
`X_e = X_{Ta} X_{T'b}`.
Catalogue: qt-def-chekhov-fock-algebra-of-a-triangulated-punctured-bordered-su. -/
theorem edgeMonomial_two_faces (q : Rˣ) (e : Δ.Edge) (T T' : Δ.Face) (a b : Fin 3) (hT : T ≠ T')
    (h : ∀ (T'' : Δ.Face) (c : Fin 3), Δ.side T'' c = e ↔ (T'', c) = (T, a) ∨ (T'', c) = (T', b)) :
    Δ.edgeMonomial R q e 1 = QuantumTorus.monomial R q Δ.facesForm (Pi.single (T, a) 1) *
      QuantumTorus.monomial R q Δ.facesForm (Pi.single (T', b) 1) := by
  rw [monomial_mul, facesForm_single, if_neg hT, zpow_zero, Units.val_one, one_smul, edgeMonomial]
  congr 1
  ext ⟨T'', c⟩
  have hne : ((T, a) : Δ.Face × Fin 3) ≠ (T', b) := fun h' => hT (Prod.ext_iff.1 h').1
  simp only [LinearMap.funLeft_apply, Function.uncurry_apply_pair, Pi.single_apply, h,
    Pi.add_apply]
  by_cases h1 : (T'', c) = (T, a)
  · rw [if_pos (Or.inl h1), if_pos h1, if_neg (h1 ▸ hne)]; rfl
  · by_cases h2 : (T'', c) = (T', b)
    · rw [if_pos (Or.inr h2), if_neg h1, if_pos h2]; rfl
    · rw [if_neg (not_or.2 ⟨h1, h2⟩), if_neg h1, if_neg h2]; rfl

/-- One face: an edge `e` carried by two sides of one face `T`, the side `b + 1` following the side
`b` counter-clockwise, is `X_e = q⁻¹ X_{T,b+1} X_{Tb} = q X_{Tb} X_{T,b+1}`.
Catalogue: qt-def-chekhov-fock-algebra-of-a-triangulated-punctured-bordered-su. -/
theorem edgeMonomial_one_face (q : Rˣ) (e : Δ.Edge) (T : Δ.Face) (b : Fin 3)
    (h : ∀ (T' : Δ.Face) (c : Fin 3), Δ.side T' c = e ↔ (T', c) = (T, b + 1) ∨ (T', c) = (T, b)) :
    Δ.edgeMonomial R q e 1 = ((q⁻¹ : Rˣ) : R) •
        (QuantumTorus.monomial R q Δ.facesForm (Pi.single (T, b + 1) 1) *
          QuantumTorus.monomial R q Δ.facesForm (Pi.single (T, b) 1)) ∧
      Δ.edgeMonomial R q e 1 = (q : R) •
        (QuantumTorus.monomial R q Δ.facesForm (Pi.single (T, b) 1) *
          QuantumTorus.monomial R q Δ.facesForm (Pi.single (T, b + 1) 1)) := by
  have h1 : triangleAlgebraForm (Pi.single (b + 1) 1) (Pi.single b 1) = 1 := by
    fin_cases b <;> simp [triangleAlgebraForm, Fin.sum_univ_three]
  have h2 : triangleAlgebraForm (Pi.single b 1) (Pi.single (b + 1) 1) = -1 := by
    fin_cases b <;> simp [triangleAlgebraForm, Fin.sum_univ_three]
  have hne : ((T, b + 1) : Δ.Face × Fin 3) ≠ (T, b) := by
    intro h'
    have := congrArg Prod.snd h'
    fin_cases b <;> simp at this
  have hv : Δ.edgeMonomial R q e 1 =
      QuantumTorus.monomial R q Δ.facesForm (Pi.single (T, b + 1) 1 + Pi.single (T, b) 1) := by
    rw [edgeMonomial]
    congr 1
    ext ⟨T', c⟩
    simp only [LinearMap.funLeft_apply, Function.uncurry_apply_pair, Pi.single_apply, h,
      Pi.add_apply]
    by_cases g1 : (T', c) = (T, b + 1)
    · rw [if_pos (Or.inl g1), if_pos g1, if_neg (g1 ▸ hne)]; rfl
    · by_cases g2 : (T', c) = (T, b)
      · rw [if_pos (Or.inr g2), if_neg g1, if_pos g2]; rfl
      · rw [if_neg (not_or.2 ⟨g1, g2⟩), if_neg g1, if_neg g2]; rfl
  refine ⟨?_, ?_⟩
  · rw [monomial_mul, facesForm_single, if_pos rfl, h1, smul_smul, ← Units.val_mul, zpow_one,
      inv_mul_cancel, Units.val_one, one_smul, hv]
  · rw [monomial_mul, facesForm_single, if_pos rfl, h2, smul_smul, ← Units.val_mul, zpow_neg,
      zpow_one, mul_inv_cancel, Units.val_one, one_smul, hv, add_comm]

/-- Power: `X_e^n = (X_e)^n` for every `n : ℤ`, `X_e` a unit of `⊗_j T^q_{T_j}`; for `n : ℕ` the
plain power.
Catalogue: qt-def-chekhov-fock-algebra-of-a-triangulated-punctured-bordered-su. -/
theorem edgeMonomial_zpow (q : Rˣ) (e : Δ.Edge) :
    (∃ u : (Δ.FaceTensor R q)ˣ, (u : Δ.FaceTensor R q) = Δ.edgeMonomial R q e 1 ∧
      ∀ n : ℤ, ((u ^ n : (Δ.FaceTensor R q)ˣ) : Δ.FaceTensor R q) = Δ.edgeMonomial R q e n) ∧
    ∀ n : ℕ, Δ.edgeMonomial R q e n = Δ.edgeMonomial R q e 1 ^ n := by
  set L := LinearMap.funLeft ℤ ℤ (Function.uncurry Δ.side)
  have hL : ∀ m : ℤ, L (Pi.single e m) = m • L (Pi.single e 1) := fun m => by
    ext p
    simp [L, LinearMap.funLeft_apply, Pi.single_apply]
  have h0 : Δ.edgeMonomial R q e 0 = 1 := by
    rw [edgeMonomial, Pi.single_zero, map_zero, monomial_zero]
  have hmul : ∀ m n : ℤ, Δ.edgeMonomial R q e m * Δ.edgeMonomial R q e n =
      Δ.edgeMonomial R q e (m + n) := fun m n => by
    simp only [edgeMonomial]
    rw [monomial_mul, ← map_add, ← Pi.single_add]
    change ((q ^ Δ.facesForm (L (Pi.single e m)) (L (Pi.single e n)) : Rˣ) : R) • _ = _
    rw [hL m, hL n]
    simp only [map_zsmul, LinearMap.smul_apply, facesForm_self, smul_zero, zpow_zero,
      Units.val_one, one_smul]
  let u : (Δ.FaceTensor R q)ˣ :=
    ⟨Δ.edgeMonomial R q e 1, Δ.edgeMonomial R q e (-1), by rw [hmul, add_neg_cancel, h0],
      by rw [hmul, neg_add_cancel, h0]⟩
  have hu : ∀ n : ℤ, ((u ^ n : (Δ.FaceTensor R q)ˣ) : Δ.FaceTensor R q) =
      Δ.edgeMonomial R q e n := fun n => by
    induction n using Int.induction_on with
    | zero => rw [zpow_zero, Units.val_one, h0]
    | succ n ih => rw [zpow_add_one, Units.val_mul, ih, hmul]
    | pred n ih =>
      rw [zpow_sub_one, Units.val_mul, ih]
      change _ * Δ.edgeMonomial R q e (-1) = _
      rw [hmul, sub_eq_add_neg]
  refine ⟨⟨u, rfl, hu⟩, fun n => ?_⟩
  rw [← hu (n : ℤ), zpow_natCast, Units.val_pow_eq_pow_val]

end EdgeMonomial

end ChekhovFockTriangulatedFurtherChecks
