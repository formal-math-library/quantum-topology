import Canon.Published2.QuantumTorus.MultLinear
import Canon.Published2.QuantumTorus.Frobenius
import Canon.Lemmas.SharedLemmasB.TwistedGroupAlgebra
import Canon.Lemmas.Cluster.TorusModel
import Canon.Lemmas.QuantumTorus.FractionFieldRestrict
import Canon.Lemmas.Skein.QuantumTorusRankTwo
import Canon.Skein.QuantumTorus.Based

/-!
# Tests of the multiplicatively linear homomorphisms of quantum tori

* The matrix form: for integer matrices with `H B Hᵀ = r A` it is the only algebra map with
  `x ^ k ↦ y ^ (k H)`.
* Properties: the condition on the two products is necessary; the homomorphism of an injective map
  is injective; identity and composites.
* The shear-to-skein map of the pentagon.
* Neighbours in the library: the functoriality of the quantum torus, the Frobenius homomorphism and
  the monomial map of the quantum torus of a bilinear form.
* The extension to the skew fields of fractions: it is the only algebra map that extends the
  homomorphism, it is injective, and its values on fractions.
* What fails: exchanging the two generators of the quantum torus of rank two is no algebra map.
-/

namespace Published2.QuantumTorus.MultLinearSanity

open Skein Skein.QuantumTorus Cluster.TorusModel Matrix

variable {R : Type*} [CommRing R] {q q' q'' : Rˣ} {Λ Λ' Λ'' : Type*} [AddCommGroup Λ]
  [AddCommGroup Λ'] [AddCommGroup Λ''] {ω : Λ →+ Λ →+ ℤ} {ω' : Λ' →+ Λ' →+ ℤ}
  {ω'' : Λ'' →+ Λ'' →+ ℤ}

/-! ### Values and uniqueness -/

/-- The homomorphism sends `e a` to `e (φ a)`. -/
theorem multLinearHom_e (φ : Λ →+ Λ') (h : ∀ a b, q' ^ ω' (φ a) (φ b) = q ^ ω a b) (a : Λ) :
    multLinearHom φ h (e (R := R) q ω a) = e q' ω' (φ a) :=
  lift_e _ _ _ a

/-- It is the only linear map with these values. -/
theorem eq_multLinearHom (φ : Λ →+ Λ') (h : ∀ a b, q' ^ ω' (φ a) (φ b) = q ^ ω a b)
    (f : Skein.QuantumTorus R q ω →ₗ[R] Skein.QuantumTorus R q' ω')
    (hf : ∀ a, f (e q ω a) = e q' ω' (φ a)) : f = (multLinearHom φ h).toLinearMap :=
  linearMap_ext fun a => (hf a).trans (multLinearHom_e φ h a).symm

/-- The condition on the products is necessary: an algebra map with `e a ↦ e (φ a)` exists only
when `φ` carries the scalars of the first product to those of the second one. -/
theorem exists_algHom_iff (φ : Λ →+ Λ') :
    (∃ ψ : Skein.QuantumTorus R q ω →ₐ[R] Skein.QuantumTorus R q' ω',
      ∀ a, ψ (e q ω a) = e q' ω' (φ a)) ↔ ∀ a b, q' ^ ω' (φ a) (φ b) = q ^ ω a b := by
  refine ⟨?_, fun h => ⟨multLinearHom φ h, multLinearHom_e φ h⟩⟩
  rintro ⟨ψ, hψ⟩ a b
  have h1 := congrArg ψ (e_mul_e (R := R) (q := q) (ω := ω) a b)
  rw [map_mul, map_smul, hψ, hψ, hψ, e_mul_e, map_add] at h1
  exact Units.ext (smul_e_injective _ h1)

/-- The additive map `k ↦ k H` of an integer matrix `H`, on row vectors. -/
def rowMul {I J : Type*} [Fintype I] (H : Matrix I J ℤ) : (I → ℤ) →+ (J → ℤ) :=
  H.vecMulLinear.toAddMonoidHom

/-- For integer matrices with `H B Hᵀ = r A` the map `k ↦ k H` carries the scalars of the quantum
torus of `A` with the parameter `u ^ r` to those of the quantum torus of `B` with the parameter
`u`. -/
theorem rowMul_compatible {I J : Type*} [Fintype I] [Fintype J] (u : Rˣ) (r : ℤ) (A : Matrix I I ℤ)
    (B : Matrix J J ℤ) (H : Matrix I J ℤ) (hH : H * B * Hᵀ = r • A) (k l : I → ℤ) :
    u ^ form B (rowMul H k) (rowMul H l) = (u ^ r) ^ form A k l := by
  rw [← zpow_mul]
  congr 1
  change (k ᵥ* H) ⬝ᵥ (B *ᵥ (l ᵥ* H)) = r * (k ⬝ᵥ A *ᵥ l)
  rw [← mulVec_transpose H l, mulVec_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← Matrix.mul_assoc,
    hH, smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- The matrix form. For integer matrices with `H B Hᵀ = r A` an algebra map from the quantum torus
of `A` with the parameter `u ^ r` to the quantum torus of `B` with the parameter `u` sends every
monomial `x ^ k` to `y ^ (k H)` exactly when it is the multiplicatively linear homomorphism of
`k ↦ k H`. -/
theorem forall_monomial_iff {I J : Type*} [Fintype I] [Fintype J] (u : Rˣ) (r : ℤ)
    (A : Matrix I I ℤ) (B : Matrix J J ℤ) (H : Matrix I J ℤ) (hH : H * B * Hᵀ = r • A)
    (ψ : Skein.QuantumTorus R (u ^ r) (form A) →ₐ[R] Skein.QuantumTorus R u (form B)) :
    (∀ k, ψ (e (u ^ r) (form A) k) = e u (form B) (k ᵥ* H)) ↔
      ψ = multLinearHom (rowMul H) (rowMul_compatible u r A B H hH) := by
  refine ⟨fun h => algHom_ext fun k => ?_, ?_⟩
  · rw [h k]
    exact (multLinearHom_e (rowMul H) _ k).symm
  · rintro rfl k
    exact multLinearHom_e _ _ k

/-! ### Properties -/

/-- The homomorphism of an injective map of exponents is injective. -/
theorem multLinearHom_injective (φ : Λ →+ Λ') (h : ∀ a b, q' ^ ω' (φ a) (φ b) = q ^ ω a b)
    (hφ : Function.Injective φ) : Function.Injective (multLinearHom (R := R) φ h) :=
  injective_of_forall_e (multLinearHom φ h).toLinearMap φ hφ (multLinearHom_e φ h)

/-- The homomorphism of the identity is the identity. -/
theorem multLinearHom_id (h : ∀ a b, q ^ ω (AddMonoidHom.id Λ a) (AddMonoidHom.id Λ b) = q ^ ω a b) :
    multLinearHom (AddMonoidHom.id Λ) h = AlgHom.id R (Skein.QuantumTorus R q ω) :=
  algHom_ext fun a => multLinearHom_e _ _ a

/-- The homomorphism of a composite is the composite. -/
theorem multLinearHom_comp (φ : Λ →+ Λ') (φ' : Λ' →+ Λ'')
    (h : ∀ a b, q' ^ ω' (φ a) (φ b) = q ^ ω a b)
    (h' : ∀ a b, q'' ^ ω'' (φ' a) (φ' b) = q' ^ ω' a b) :
    (multLinearHom φ' h').comp (multLinearHom (R := R) φ h) =
      multLinearHom (φ'.comp φ) (fun a b => (h' _ _).trans (h a b)) :=
  algHom_ext fun a => by
    rw [AlgHom.comp_apply, multLinearHom_e, multLinearHom_e, multLinearHom_e, AddMonoidHom.comp_apply]

/-! ### The shear-to-skein map of the pentagon -/

/-- The face matrix of the two diagonals `13` and `14` of a pentagon with the vertices `1, …, 5`. -/
def innerFace : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, 0]

/-- The rows of the two diagonals in the face matrix of the pentagon; the columns belong to the
edges `13`, `14`, `12`, `23`, `34`, `45`, `51`. -/
def face : Matrix (Fin 2) (Fin 7) ℤ := !![0, -1, 1, -1, 1, 0, 0; 1, 0, 0, 0, -1, 1, -1]

/-- The vertex matrix of the pentagon, for the edges in the same order. -/
def vertex : Matrix (Fin 7) (Fin 7) ℤ :=
  !![0, 1, -1, 1, -1, 0, 1;
    -1, 0, -1, 0, 1, -1, 1;
    1, 1, 0, -1, 0, 0, 1;
    -1, 0, 1, 0, -1, 0, 0;
    1, -1, 0, 1, 0, -1, 0;
    0, 1, 0, 0, 1, 0, -1;
    -1, -1, -1, 0, 0, 1, 0]

/-- The face matrix and the vertex matrix of the pentagon satisfy `H P Hᵀ = -4 Q`. -/
theorem face_mul_vertex : face * vertex * faceᵀ = (-4 : ℤ) • innerFace := by decide

/-- The shear-to-skein map of the pentagon, for the parameter `v` in the place of `q ^ (1 / 8)`. -/
noncomputable def shearToSkein (v : Rˣ) :
    Skein.QuantumTorus R (v ^ (-4 : ℤ)) (form innerFace) →ₐ[R] Skein.QuantumTorus R v (form vertex) :=
  multLinearHom (rowMul face) (rowMul_compatible v (-4) innerFace vertex face face_mul_vertex)

/-- The shear-to-skein map of the pentagon sends the shear coordinate of the diagonal `13` to the
monomial `[x₁₂ x₂₃⁻¹ x₃₄ x₁₄⁻¹]` and that of the diagonal `14` to `[x₁₃ x₃₄⁻¹ x₄₅ x₅₁⁻¹]`. -/
theorem shearToSkein_e (v : Rˣ) :
    shearToSkein v (e (R := R) (v ^ (-4 : ℤ)) (form innerFace) ![1, 0]) =
        e v (form vertex) ![0, -1, 1, -1, 1, 0, 0] ∧
      shearToSkein v (e (R := R) (v ^ (-4 : ℤ)) (form innerFace) ![0, 1]) =
        e v (form vertex) ![1, 0, 0, 0, -1, 1, -1] := by
  constructor
  · rw [shearToSkein, multLinearHom_e]; congr 1; decide
  · rw [shearToSkein, multLinearHom_e]; congr 1; decide

/-- The shear-to-skein map of the pentagon is injective. -/
theorem shearToSkein_injective (v : Rˣ) : Function.Injective (shearToSkein (R := R) v) := by
  refine multLinearHom_injective _ _ fun k l h => ?_
  have h2 : k 0 = l 0 := by simpa [rowMul, face, vecMul, dotProduct] using congrFun h 2
  have h5 : k 1 = l 1 := by simpa [rowMul, face, vecMul, dotProduct] using congrFun h 5
  funext i
  fin_cases i
  exacts [h2, h5]

/-! ### Neighbours in the library -/

/-- For one parameter and a map that carries the form `ω` to the form `ω'` this is the functoriality
of the quantum torus. -/
theorem multLinearHom_eq_map (φ : Λ →+ Λ') (h : ∀ a b, ω' (φ a) (φ b) = ω a b)
    (h' : ∀ a b, q ^ ω' (φ a) (φ b) = q ^ ω a b) :
    multLinearHom φ h' = Skein.QuantumTorus.map (R := R) (q := q) φ h :=
  algHom_ext fun a => (multLinearHom_e _ _ a).trans (map_e φ h a).symm

/-- The multiplication by `N` carries the scalars of the quantum torus with the parameter
`q ^ N ^ 2` to those of the quantum torus with the parameter `q`. -/
theorem nsmul_compatible (N : ℕ) (a b : Λ) :
    q ^ ω (nsmulAddMonoidHom N a) (nsmulAddMonoidHom N b) = (q ^ N ^ 2) ^ ω a b := by
  change q ^ ω (N • a) (N • b) = (q ^ N ^ 2) ^ ω a b
  rw [← zpow_natCast q, ← zpow_mul, map_nsmul, map_nsmul, AddMonoidHom.nsmul_apply, smul_smul,
    nsmul_eq_mul, sq]

/-- The Frobenius homomorphism is the multiplicatively linear homomorphism of the multiplication
by `N`. -/
theorem multLinearHom_eq_frobenius (N : ℕ) :
    multLinearHom (nsmulAddMonoidHom N) (nsmul_compatible N) = frobenius (R := R) q ω N :=
  algHom_ext fun a => by
    rw [multLinearHom_e]
    exact (lift_e (q := q ^ N ^ 2) (fun a => e (R := R) q ω (N • a)) _ _ a).symm

/-- For the quantum tori of two bilinear forms the homomorphism is the monomial map. -/
theorem multLinearHom_eq_monomialMap {B : LinearMap.BilinForm ℤ Λ} {B' : LinearMap.BilinForm ℤ Λ'}
    (hB : ∀ a b, B a b = ω a b) (hB' : ∀ a b, B' a b = ω' a b) (φ : Λ →+ Λ')
    (h : ∀ a b, q' ^ ω' (φ a) (φ b) = q ^ ω a b) (x : Skein.QuantumTorus R q ω) :
    SharedLemmasB.quantumTorusEquiv q' hB' (multLinearHom φ h x) =
      LinearMap.BilinForm.QuantumTorus.monomialMap q q' B B' φ
        (SharedLemmasB.quantumTorusEquiv q hB x) := by
  have key : (SharedLemmasB.quantumTorusEquiv q' hB').toLinearMap ∘ₗ (multLinearHom φ h).toLinearMap =
      LinearMap.BilinForm.QuantumTorus.monomialMap q q' B B' φ ∘ₗ
        (SharedLemmasB.quantumTorusEquiv (R := R) q hB).toLinearMap := by
    refine linearMap_ext fun a => ?_
    have h1 : LinearMap.BilinForm.QuantumTorus.basis (R := R) q B a =
        LinearMap.BilinForm.QuantumTorus.monomial R q B a := by
      simp [LinearMap.BilinForm.QuantumTorus.basis]
    have h2 : LinearMap.BilinForm.QuantumTorus.monomialMap (R := R) q q' B B' φ
        (LinearMap.BilinForm.QuantumTorus.monomial R q B a) =
          LinearMap.BilinForm.QuantumTorus.monomial R q' B' (φ a) := by
      rw [← h1]
      exact Module.Basis.constr_basis _ _ _ _
    change SharedLemmasB.quantumTorusEquiv q' hB' (multLinearHom φ h (e q ω a)) =
      LinearMap.BilinForm.QuantumTorus.monomialMap q q' B B' φ
        (SharedLemmasB.quantumTorusEquiv q hB (e q ω a))
    rw [multLinearHom_e, SharedLemmasB.quantumTorusEquiv_e, SharedLemmasB.quantumTorusEquiv_e, h2]
  exact LinearMap.congr_fun key x

/-! ### What fails -/

/-- Exchanging the two generators of the quantum torus of rank two, which reverses the sign of the
determinant form, is no algebra map for the rational parameter `2`. -/
theorem not_exists_swap (q : ℚˣ) (hq : (q : ℚ) = 2) :
    ¬ ∃ ψ : Skein.QuantumTorus ℚ q detForm →ₐ[ℚ] Skein.QuantumTorus ℚ q detForm,
      ∀ a, ψ (e q detForm a) = e q detForm (AddEquiv.prodComm (M := ℤ) (N := ℤ) a) := by
  intro h
  have h1 := (exists_algHom_iff (AddEquiv.prodComm (M := ℤ) (N := ℤ)).toAddMonoidHom).1 h
    (1, 0) (0, 1)
  have h2 : q ^ (-1 : ℤ) = q ^ (1 : ℤ) := h1
  have h3 := congrArg Units.val h2
  rw [zpow_neg_one, zpow_one, Units.val_inv_eq_inv_val, hq] at h3
  norm_num at h3

/-! ### Skew fields of fractions -/

section Fractions

variable [IsDomain R] [UniqueSums Λ] [UniqueSums Λ']

/-- The extension to the skew fields of fractions restricts to the homomorphism of quantum tori. -/
theorem multLinearFractionHom_toFractionField (φ : Λ →+ Λ')
    (h : ∀ a b, q' ^ ω' (φ a) (φ b) = q ^ ω a b) (hφ : Function.Injective φ)
    (x : Skein.QuantumTorus R q ω) :
    multLinearFractionHom φ h hφ (toFractionField q ω x) =
      toFractionField q' ω' (multLinearHom φ h x) :=
  FractionField.map_toFractionField _ _ x

/-- The extension sends the fraction `Q⁻¹ P` to the fraction of the images. -/
theorem multLinearFractionHom_fraction (φ : Λ →+ Λ')
    (h : ∀ a b, q' ^ ω' (φ a) (φ b) = q ^ ω a b) (hφ : Function.Injective φ)
    (P Q : Skein.QuantumTorus R q ω) :
    multLinearFractionHom φ h hφ ((toFractionField q ω Q)⁻¹ * toFractionField q ω P) =
      (toFractionField q' ω' (multLinearHom φ h Q))⁻¹ *
        toFractionField q' ω' (multLinearHom φ h P) := by
  rw [map_mul, map_inv₀, multLinearFractionHom_toFractionField, multLinearFractionHom_toFractionField]

/-- A value: the inverse of `1 + e a` goes to the inverse of `1 + e (φ a)`. -/
theorem multLinearFractionHom_inv_one_add (φ : Λ →+ Λ')
    (h : ∀ a b, q' ^ ω' (φ a) (φ b) = q ^ ω a b) (hφ : Function.Injective φ) (a : Λ) :
    multLinearFractionHom φ h hφ (1 + toFractionField (R := R) q ω (e q ω a))⁻¹ =
      (1 + toFractionField q' ω' (e q' ω' (φ a)))⁻¹ := by
  rw [map_inv₀, map_add, map_one, multLinearFractionHom_toFractionField, multLinearHom_e]

/-- The extension is the only algebra map with `e a ↦ e (φ a)`. -/
theorem eq_multLinearFractionHom (φ : Λ →+ Λ')
    (h : ∀ a b, q' ^ ω' (φ a) (φ b) = q ^ ω a b) (hφ : Function.Injective φ)
    (ψ : FractionField R q ω →ₐ[R] FractionField R q' ω')
    (hψ : ∀ a, ψ (toFractionField q ω (e q ω a)) = toFractionField q' ω' (e q' ω' (φ a))) :
    ψ = multLinearFractionHom φ h hφ :=
  FractionField.algHom_ext_e fun a => by
    rw [hψ, multLinearFractionHom_toFractionField, multLinearHom_e]

/-- The extension is injective. -/
theorem multLinearFractionHom_injective (φ : Λ →+ Λ')
    (h : ∀ a b, q' ^ ω' (φ a) (φ b) = q ^ ω a b) (hφ : Function.Injective φ) :
    Function.Injective (multLinearFractionHom (R := R) φ h hφ) :=
  FractionField.map_injective _ _

/-- For one parameter and a map that carries the form `ω` to the form `ω'` the extension is the
library's embedding of the skew field of fractions of a sublattice. -/
theorem multLinearFractionHom_eq_mapLattice (φ : Λ →+ Λ') (h : ∀ a b, ω' (φ a) (φ b) = ω a b)
    (h' : ∀ a b, q ^ ω' (φ a) (φ b) = q ^ ω a b) (hφ : Function.Injective φ) :
    multLinearFractionHom φ h' hφ = FractionField.mapLattice (R := R) (q := q) φ h hφ :=
  FractionField.algHom_ext_e fun a => by
    rw [multLinearFractionHom_toFractionField, multLinearHom_e,
      FractionField.mapLattice_toFractionField_e]

end Fractions

end Published2.QuantumTorus.MultLinearSanity
