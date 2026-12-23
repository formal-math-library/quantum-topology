/-
Tests for the bimodule of an inclusion of algebras.
-/
import Canon.Lemmas.Subfactor.BridgeTransfer
import Canon.Published2.Sector.Inclusion
import Canon.Subfactor.Witnesses.SubgroupIndex

/-!
# Tests for the bimodule of an inclusion of algebras

The isomorphism takes the columns of the idempotent to the elements of the basis. The matrix units
are a basis of the `2 × 2` matrices over the scalars, and every subfactor of finite index has a
basis, for example the subfactor of index `2` of the affine group of the rational line.
-/

namespace Published2.AmplifiedEndInclusionSanity

open CategoryTheory AmplifiedEnd

universe w u

variable {k : Type w} [CommRing k] {M : Type u} [Ring M] [Algebra k M]

/-- Value. The isomorphism takes the columns of `ρ(1)` to the elements of the basis. -/
theorem inclusionIso_oneColumn (N : Subalgebra k M) (ρ : AmplifiedEnd k N) (q : ρ.index → M)
    (basis : ∀ m : M, ∃! x : ρ.index → N, (ρ 1).mulVec x = x ∧ ∑ i, q i * x i = m)
    (left : ∀ (a : N) (j : ρ.index), a * q j = ∑ i, q i * ρ a i j) (j : ρ.index) :
    (Subfactor.algBimod.equiv N.val N.val).symm
      ((inclusionIso N ρ q basis left).hom.hom (ρ.oneColumn j)) = q j :=
  (left 1 j).symm.trans (one_mul _)

section

variable {N : Subalgebra k M} {J : Type} [Fintype J] (q : J → M) (φ : M → J → N)
  (add : ∀ x y, φ (x + y) = φ x + φ y) (mul : ∀ x (a : N) i, φ (x * a) i = φ x i * a)
  (sum : ∀ x, ∑ i, q i * φ x i = x)

include add mul in
private theorem coord_sum (a : M) (x : J → N) (i : J) :
    φ (a * ∑ j, q j * x j) i = ∑ j, φ (a * q j) i * x j := by
  have h := congrFun (map_sum (AddMonoidHom.mk' φ add) (fun j => a * q j * x j) Finset.univ) i
  rw [Finset.mul_sum]
  simp only [← mul_assoc]
  refine h.trans ((Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun j _ => mul _ _ _))

/-- The amplified endomorphism `ρ(a)ᵢⱼ = φᵢ(a qⱼ)` for a finite family `q` with coordinates `φ`. -/
private def ofCoordinates : AmplifiedEnd k N where
  index := J
  toHom :=
    { toFun := fun a => Matrix.of fun i j => φ (a * q j) i
      map_smul' := fun c a => Matrix.ext fun i j => by
        have h : (c • a : N) * q j = a * q j * (algebraMap k N c : N) := by
          rw [Subalgebra.coe_smul, smul_mul_assoc, Algebra.smul_def, Algebra.commutes]
          rfl
        refine (congrFun (congrArg φ h) i).trans ((mul _ _ i).trans ?_)
        exact (Algebra.commutes c _).symm.trans (Algebra.smul_def c _).symm
      map_zero' := Matrix.ext fun i j =>
        congrFun ((congrArg φ (zero_mul (q j))).trans (map_zero (AddMonoidHom.mk' φ add))) i
      map_add' := fun a b => Matrix.ext fun i j =>
        congrFun ((congrArg φ (add_mul (a : M) b (q j))).trans (add _ _)) i
      map_mul' := fun a b => Matrix.ext fun i j => by
        refine Eq.trans ?_ (coord_sum q φ add mul a (φ (b * q j)) i)
        rw [sum, ← mul_assoc]
        rfl }

end

/-- Example. A finite family `q` of elements of `M` with coordinates `φ` in `N`, such as a
Pimsner–Popa basis, is a basis as needed for the isomorphism. -/
theorem exists_basis (N : Subalgebra k M) {J : Type} [Fintype J] (q : J → M) (φ : M → J → N)
    (add : ∀ x y, φ (x + y) = φ x + φ y) (mul : ∀ x (a : N) i, φ (x * a) i = φ x i * a)
    (sum : ∀ x, ∑ i, q i * φ x i = x) :
    ∃ (ρ : AmplifiedEnd k N) (q' : ρ.index → M), Set.range q' = Set.range q ∧
      (∀ m : M, ∃! x : ρ.index → N, (ρ 1).mulVec x = x ∧ ∑ i, q' i * x i = m) ∧
        ∀ (a : N) (j : ρ.index), a * q' j = ∑ i, q' i * ρ a i j := by
  refine ⟨ofCoordinates q φ add mul sum, q, rfl, fun m => ⟨φ m, ⟨?_, sum m⟩, fun x hx => ?_⟩,
    fun a j => (sum _).symm⟩
  · ext i
    refine congrArg _ ((coord_sum q φ add mul 1 (φ m) i).symm.trans ?_)
    rw [sum, one_mul]
  · rw [← hx.1, ← hx.2]
    ext i
    refine congrArg _ ((coord_sum q φ add mul 1 x i).symm.trans ?_)
    rw [one_mul]
    rfl

/-- Example. The four matrix units are a basis of the `2 × 2` matrices over the scalars, so the
matrices, as a bimodule over the scalars, are the bimodule of an amplified endomorphism. -/
theorem exists_iso_scalars :
    ∃ (ρ : AmplifiedEnd ℂ (⊥ : Subalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)))
      (q : ρ.index → Matrix (Fin 2) (Fin 2) ℂ)
      (f : ρ.bimodule ≅ Subfactor.inclusionBimodule (⊥ : Subalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ))),
      Set.range q = Set.range (fun p : Fin 2 × Fin 2 => Matrix.single p.1 p.2 1) ∧
        ∀ j, f.hom.hom (ρ.oneColumn j) = Subfactor.algBimod.equiv _ _ (q j) := by
  have mul (x : Matrix (Fin 2) (Fin 2) ℂ) (a : (⊥ : Subalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)))
      (p : Fin 2 × Fin 2) : algebraMap ℂ (⊥ : Subalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ))
        ((x * a.1) p.1 p.2) = algebraMap ℂ _ (x p.1 p.2) * a := by
    obtain ⟨_, c, rfl⟩ := a
    have h : (x * algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) c) p.1 p.2 = x p.1 p.2 * c := by
      rw [← Algebra.commutes, ← Algebra.smul_def]
      exact mul_comm _ _
    exact (congrArg _ h).trans (map_mul _ _ _)
  have sum (x : Matrix (Fin 2) (Fin 2) ℂ) : ∑ p : Fin 2 × Fin 2, Matrix.single p.1 p.2 1 *
      (algebraMap ℂ (⊥ : Subalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)) (x p.1 p.2)).1 = x := by
    refine (Fintype.sum_prod_type _).trans (Eq.trans ?_ (Matrix.matrix_eq_sum_single x).symm)
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    refine (Algebra.commutes (x i j) _).symm.trans ((Algebra.smul_def _ _).symm.trans ?_)
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  obtain ⟨ρ, q, hq, h₁, h₂⟩ := exists_basis (⊥ : Subalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ))
    (fun p : Fin 2 × Fin 2 => Matrix.single p.1 p.2 1) (fun x p => algebraMap ℂ _ (x p.1 p.2))
    (fun x y => funext fun p => map_add _ _ _) mul sum
  exact ⟨ρ, q, inclusionIso _ ρ q h₁ h₂, hq, fun j =>
    (Subfactor.algBimod.equiv _ _).symm_apply_eq.1 (inclusionIso_oneColumn _ ρ q h₁ h₂ j)⟩

/-- Example. Let `N` be a von Neumann subalgebra of finite index in a factor `M` of type `II₁`, such
as a subfactor. The bimodule `M` over `N` is the bimodule of an amplified endomorphism. -/
theorem exists_iso_of_jonesIndex_ne_top {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {N M : VonNeumannAlgebra H}
    (hM : M.IsIIOneFactor) (hNM : N ≤ M) (h : VonNeumannAlgebra.jonesIndex N M ≠ ⊤) :
    ∃ ρ : AmplifiedEnd ℂ (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra),
      Nonempty (ρ.bimodule ≅ Subfactor.inclusionBimodule _) := by
  obtain ⟨τ, hτ⟩ := hM.2.2
  obtain ⟨n, b, hb, hsum⟩ :=
    VonNeumannAlgebra.exists_isQuasiBasis_of_jonesIndex_ne_top hM.1 hNM hτ h
  obtain ⟨-, hEN, hadd, -, -, hmul, -⟩ := hτ.isExpectation_traceExpectation hNM
  have hm (x : M.toSubalgebra) (i : Fin n) : star (b i) * (x : H →L[ℂ] H) ∈ M :=
    mul_mem (star_mem (hb i)) x.2
  have hr (x : M.toSubalgebra) (a : Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
      (i : Fin n) :
      VonNeumannAlgebra.traceExpectation N τ (star (b i) * ((x : H →L[ℂ] H) * a.1.1)) =
        VonNeumannAlgebra.traceExpectation N τ (star (b i) * x) * a.1.1 := by
    have h := hmul 1 (one_mem N) _ (hm x i) a.1.1 a.2
    rwa [one_mul, one_mul, mul_assoc] at h
  obtain ⟨ρ, q, -, h₁, h₂⟩ := exists_basis (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
    (fun i => ⟨b i, hb i⟩)
    (fun x i => ⟨⟨_, hNM (hEN _ (hm x i))⟩, hEN _ (hm x i)⟩)
    (fun x y => funext fun i => Subtype.ext (Subtype.ext
      ((congrArg _ (mul_add _ _ _)).trans (hadd _ (hm x i) _ (hm y i)))))
    (fun x a i => Subtype.ext (Subtype.ext (hr x a i)))
    fun x => Subtype.ext ((map_sum M.toSubalgebra.val _ _).trans (hsum x.1 x.2))
  exact ⟨ρ, ⟨inclusionIso _ ρ q h₁ h₂⟩⟩

open GroupVonNeumann in
/-- Example. In the affine group of the rational line, the von Neumann algebra of the maps that
preserve the order is a subfactor of index `2` in the algebra of the whole group, and the bimodule
of this inclusion is the bimodule of an amplified endomorphism. -/
theorem exists_iso_posAffine :
    VonNeumannAlgebra.jonesIndex (groupVN posAffine) (groupVN (⊤ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ))) = 2 ∧
      ∃ ρ : AmplifiedEnd ℂ (Subalgebra.comap (groupVN (⊤ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ))).toSubalgebra.val
        (groupVN posAffine).toSubalgebra), Nonempty (ρ.bimodule ≅ Subfactor.inclusionBimodule _) :=
  have ⟨_, hM, hNM, h⟩ := jonesIndex_groupVN_posAffine
  ⟨h, exists_iso_of_jonesIndex_ne_top hM hNM (h.trans_ne ENNReal.ofNat_ne_top)⟩

end Published2.AmplifiedEndInclusionSanity
