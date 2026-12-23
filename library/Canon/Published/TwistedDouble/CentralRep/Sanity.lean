/-
Tests for representations as central objects of twisted graded vector spaces.
-/
import Canon.Published.TwistedDouble.CentralRep
import Mathlib

/-!
# Tests for representations as central objects

* The half-braiding in coordinates.
* Morphisms between two such objects are the intertwining maps; the basis does not matter.
* Tensor products of representations give tensor products of central objects, and their braiding is
  the flip.
* The trivial representation gives the unit object, the sign representation does not.
-/

namespace Published.TwistedDouble

namespace CentralRepSanity

open CategoryTheory MonoidalCategory TensorCat groupCohomology Module

section

universe u v w w'

variable {k : Type u} [CommRing k] {G : Type v} [Group G] (ω : mulCocycles₃ G kˣ)
  {V : Type w} [AddCommGroup V] [Module k V] {ι : Type} [Fintype ι] [DecidableEq ι]
  {W : Type w'} [AddCommGroup W] [Module k W] {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The exchange matrices. -/
theorem exchange_centralRep (π : Representation k G V) (b : Basis ι k V) (g : G) :
    exchange (centralRep ω π b) g = (unitScalar ω g : k) • repMatrix π b g⁻¹ :=
  exchange_halfBraidingOfExchange _ _ _ _ _

/-- Value. For the trivial cocycle a basis vector of `U` of degree `g` is exchanged with a basis
vector `b i` by means of `(π g)⁻¹`. -/
theorem repHalfBraiding_apply (π : Representation k G V) (b : Basis ι k V)
    (U : VecG k (1 : mulCocycles₃ G kˣ)) (i j : ι) (u u' : U.ι) :
    VecG.mat ((repHalfBraiding (1 : mulCocycles₃ G kˣ) π b).β U).hom (i, u) (u', j) =
      if u = u' then b.repr (π (U.deg u)⁻¹ (b i)) j else 0 := by
  refine (halfBraiding_apply (centralRep 1 π b) U i u u' j).trans (if_congr Iff.rfl ?_ rfl)
  rw [exchange_centralRep, Matrix.smul_apply, unitScalar, repMatrix, Matrix.transpose_apply,
    LinearMap.toMatrix_apply]
  simp

/-- The matrix of a linear map, with one row for each basis vector of the source, intertwines the
matrices of two representations if the map intertwines the representations. -/
theorem repMatrix_mul_transpose_iff (π : Representation k G V) (b : Basis ι k V)
    (σ : Representation k G W) (c : Basis κ k W) (F : V →ₗ[k] W) (g : G) :
    repMatrix π b g * (LinearMap.toMatrix b c F).transpose =
        (LinearMap.toMatrix b c F).transpose * repMatrix σ c g ↔ F ∘ₗ π g = σ g ∘ₗ F := by
  rw [repMatrix, repMatrix, ← Matrix.transpose_mul, ← Matrix.transpose_mul, Matrix.transpose_inj,
    ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp, EmbeddingLike.apply_eq_iff_eq]

/-- Property. An intertwining map is a morphism of the central objects. -/
theorem exists_hom (π : Representation k G V) (b : Basis ι k V) (σ : Representation k G W)
    (c : Basis κ k W) (F : V →ₗ[k] W) (hF : ∀ g, F ∘ₗ π g = σ g ∘ₗ F) :
    ∃ f : centralRep ω π b ⟶ centralRep ω σ c,
      VecG.mat ((DrinfeldCenter.forget _).map f) = (LinearMap.toMatrix b c F).transpose := by
  refine ⟨homOfCommute (X := centralRep ω π b) (Y := centralRep ω σ c)
    (VecG.ofMat (LinearMap.toMatrix b c F).transpose fun _ _ h => absurd rfl h) fun g => ?_, rfl⟩
  rw [exchange_centralRep, exchange_centralRep]
  refine (Matrix.smul_mul _ _ _).trans (Eq.trans ?_ (Matrix.mul_smul _ _ _).symm)
  exact congrArg _ ((repMatrix_mul_transpose_iff π b σ c F g⁻¹).2 (hF g⁻¹))

/-- Property. Every morphism of the central objects is an intertwining map. -/
theorem existsUnique_intertwiner (π : Representation k G V) (b : Basis ι k V)
    (σ : Representation k G W) (c : Basis κ k W) (f : centralRep ω π b ⟶ centralRep ω σ c) :
    ∃! F : V →ₗ[k] W, (∀ g, F ∘ₗ π g = σ g ∘ₗ F) ∧
      VecG.mat ((DrinfeldCenter.forget _).map f) = (LinearMap.toMatrix b c F).transpose := by
  obtain ⟨M, hM⟩ : ∃ M : Matrix ι κ k, M = VecG.mat ((DrinfeldCenter.forget _).map f) := ⟨_, rfl⟩
  have hF : M = (LinearMap.toMatrix b c ((LinearMap.toMatrix b c).symm M.transpose)).transpose := by
    rw [LinearEquiv.apply_symm_apply, Matrix.transpose_transpose]
  refine ⟨(LinearMap.toMatrix b c).symm M.transpose, ⟨fun g => ?_, hM.symm.trans hF⟩,
    fun F' h => ?_⟩
  · have e : ((unitScalar ω g⁻¹ : k) • repMatrix π b g⁻¹⁻¹) * M =
        M * ((unitScalar ω g⁻¹ : k) • repMatrix σ c g⁻¹⁻¹) := by
      have e := exchange_mul_mat f g⁻¹
      rw [exchange_centralRep, exchange_centralRep] at e
      rw [hM]
      exact e
    rw [inv_inv, Matrix.smul_mul, Matrix.mul_smul] at e
    have e' := congrArg (fun N => (((unitScalar ω g⁻¹)⁻¹ : kˣ) : k) • N) e
    simp only [smul_smul, Units.inv_mul, one_smul] at e'
    rw [hF] at e'
    exact (repMatrix_mul_transpose_iff π b σ c _ g).1 e'
  · rw [LinearEquiv.eq_symm_apply, hM, h.2, Matrix.transpose_transpose]

/-- The matrices of two changes of basis are inverse to each other. -/
theorem toMatrix_id_transpose_mul (b : Basis ι k V) (b' : Basis κ k V) :
    (LinearMap.toMatrix b b' LinearMap.id).transpose *
      (LinearMap.toMatrix b' b LinearMap.id).transpose = 1 := by
  rw [← Matrix.transpose_mul, ← LinearMap.toMatrix_comp, LinearMap.id_comp, LinearMap.toMatrix_id,
    Matrix.transpose_one]

/-- Property. The central object does not depend on the basis, up to isomorphism. -/
theorem nonempty_iso (π : Representation k G V) (b : Basis ι k V) (b' : Basis κ k V) :
    Nonempty (centralRep ω π b ≅ centralRep ω π b') := by
  obtain ⟨f, hf⟩ := exists_hom ω π b π b' LinearMap.id fun g => rfl
  obtain ⟨f', hf'⟩ := exists_hom ω π b' π b LinearMap.id fun g => rfl
  refine ⟨⟨f, f', DrinfeldCenter.hom_ext (VecG.mat_injective ?_),
    DrinfeldCenter.hom_ext (VecG.mat_injective ?_)⟩⟩
  · exact (congrArg₂ (· * ·) hf hf').trans (toMatrix_id_transpose_mul b b')
  · exact (congrArg₂ (· * ·) hf' hf).trans (toMatrix_id_transpose_mul b' b)

/-- The matrix of a tensor product of operators. -/
theorem repMatrix_tprod (π : Representation k G V) (b : Basis ι k V) (σ : Representation k G W)
    (c : Basis κ k W) (g : G) (i i' : ι) (j j' : κ) :
    repMatrix (π.tprod σ) (b.tensorProduct c) g (i, j) (i', j') =
      repMatrix π b g i i' * repMatrix σ c g j j' := by
  simp [repMatrix, LinearMap.toMatrix_apply, mul_comm]

/-- The exchange matrices of a tensor product are those of the tensor product of the two
representations. -/
theorem exchange_tensor_centralRep (π : Representation k G V) (b : Basis ι k V)
    (σ : Representation k G W) (c : Basis κ k W) (g : G) :
    exchange (centralRep ω π b ⊗ centralRep ω σ c) g =
      exchange (centralRep ω (π.tprod σ) (b.tensorProduct c)) g := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  refine (exchange_tensor (centralRep ω π b) (centralRep ω σ c) g i i' j j').trans ?_
  rw [exchange_centralRep, exchange_centralRep, exchange_centralRep]
  refine Eq.trans ?_ (congrArg (fun s => (unitScalar ω g : k) * s)
    (repMatrix_tprod π b σ c g⁻¹ i i' j j')).symm
  change (ω.1 1 1 g : k) * (((unitScalar ω g : k) * repMatrix σ c g⁻¹ j j') *
      ((((ω.1 1 g 1)⁻¹ : kˣ) : k) * (((unitScalar ω g : k) * repMatrix π b g⁻¹ i i') *
        (ω.1 g 1 1 : k)))) =
    (unitScalar ω g : k) * (repMatrix π b g⁻¹ i i' * repMatrix σ c g⁻¹ j j')
  have h : (unitScalar ω g : k) * ((ω.1 1 1 g : k) * (ω.1 g 1 1 : k)) = 1 := by
    rw [unitScalar, ← Units.val_mul, Units.inv_mul]
  rw [cocycle_one_mid_one, inv_one, Units.val_one]
  linear_combination (unitScalar ω g : k) * repMatrix π b g⁻¹ i i' * repMatrix σ c g⁻¹ j j' * h

/-- Property. The tensor product of two representations gives the tensor product of their central
objects. -/
theorem nonempty_tensor_iso (π : Representation k G V) (b : Basis ι k V) (σ : Representation k G W)
    (c : Basis κ k W) : Nonempty (centralRep ω π b ⊗ centralRep ω σ c ≅
      centralRep ω (π.tprod σ) (b.tensorProduct c)) := by
  refine ⟨⟨homOfCommute (VecG.ofMat (1 : Matrix (ι × κ) (ι × κ) k)
      fun _ _ h => absurd (mul_one 1) h) fun g => ?_,
    homOfCommute (VecG.ofMat (1 : Matrix (ι × κ) (ι × κ) k)
      fun _ _ h => absurd (mul_one 1).symm h) fun g => ?_,
    DrinfeldCenter.hom_ext (VecG.mat_injective ?_),
    DrinfeldCenter.hom_ext (VecG.mat_injective ?_)⟩⟩
  · exact (Matrix.mul_one _).trans ((exchange_tensor_centralRep ω π b σ c g).trans
      (Matrix.one_mul _).symm)
  · exact (Matrix.mul_one _).trans ((exchange_tensor_centralRep ω π b σ c g).symm.trans
      (Matrix.one_mul _).symm)
  · exact Matrix.mul_one (1 : Matrix (ι × κ) (ι × κ) k)
  · exact Matrix.mul_one (1 : Matrix (ι × κ) (ι × κ) k)

/-- Property. The braiding of two such central objects is the flip. -/
theorem braiding_centralRep (π : Representation k G V) (b : Basis ι k V) (σ : Representation k G W)
    (c : Basis κ k W) (i i' : ι) (j j' : κ) :
    VecG.mat ((DrinfeldCenter.forget _).map (β_ (centralRep ω π b) (centralRep ω σ c)).hom) (i, j)
      (j', i') = if j = j' then (if i = i' then 1 else 0) else 0 := by
  have h : exchange (centralRep ω π b) 1 i i' = if i = i' then 1 else 0 := by
    rw [exchange_centralRep, inv_one, repMatrix_one, unitScalar, cocycle_one_mid_one]
    simp [Matrix.one_apply]
  rw [DrinfeldCenter.forget_map_braiding_hom]
  refine (halfBraiding_apply (centralRep ω π b) (space (centralRep ω σ c)) i j j' i').trans ?_
  by_cases hj : j = j'
  · exact (if_pos hj).trans (h.trans (if_pos hj).symm)
  · exact (if_neg hj).trans (if_neg hj).symm

/-- The representation on the line given by a character. -/
def character (χ : G →* kˣ) : Representation k G k where
  toFun g := LinearMap.lsmul k k (χ g : k)
  map_one' := by
    ext
    simp
  map_mul' g h := by
    ext
    simp

/-- Example. The central object of a character `χ` is the unit object with the half-braiding with
`δ_g` multiplied by `(χ g)⁻¹`. -/
theorem exchange_character (χ : G →* kˣ) (g : G) :
    exchange (centralRep (1 : mulCocycles₃ G kˣ) (character χ) (Basis.singleton PUnit k)) g
      PUnit.unit PUnit.unit = (χ g⁻¹ : k) := by
  rw [exchange_centralRep, Matrix.smul_apply, repMatrix, Matrix.transpose_apply,
    LinearMap.toMatrix_apply]
  simp [character, unitScalar]

/-- Example. The trivial representation on the line gives the unit object of the centre. -/
theorem centralRep_trivial :
    centralRep ω (Representation.trivial k G k) (Basis.singleton PUnit k) =
      𝟙_ (DrinfeldCenter (VecG k ω)) := by
  refine congrArg (DrinfeldCenter.mk (𝟙_ (VecG k ω)))
    (halfBraiding_ext (b' := Sigma.snd (show Center (VecG k ω) from 𝟙_ (DrinfeldCenter (VecG k ω))))
      fun g => (exchange_centralRep ω _ _ g).trans (Eq.trans ?_ (exchange_unit g).symm))
  refine congrArg _ ?_
  rw [repMatrix]
  exact (congrArg Matrix.transpose (LinearMap.toMatrix_id _)).trans Matrix.transpose_one

/-- The exchange matrices of the unit object have one entry. -/
theorem exchange_unit_apply (g : G) :
    exchange (𝟙_ (DrinfeldCenter (VecG k ω))) g PUnit.unit PUnit.unit = (unitScalar ω g : k) :=
  (congrArg (fun A => A PUnit.unit PUnit.unit) (exchange_unit g)).trans (mul_one _)

end

/-- Value. If `π g` is the multiplication by `2`, the line is exchanged with `δ_g` by means of the
factor `1 / 2`. -/
theorem repHalfBraiding_two (π : Representation ℚ (Multiplicative ℤ) ℚ)
    (h : π (Multiplicative.ofAdd 1) 1 = 2) :
    VecG.mat ((repHalfBraiding 1 π (Basis.singleton PUnit ℚ)).β
      (VecG.single ℚ 1 (Multiplicative.ofAdd 1))).hom (PUnit.unit, PUnit.unit)
        (PUnit.unit, PUnit.unit) = 1 / 2 := by
  have h' : π (Multiplicative.ofAdd 1)⁻¹ (π (Multiplicative.ofAdd 1) 1) = 1 := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one π, Module.End.one_apply]
  rw [h, show (2 : ℚ) = (2 : ℚ) • 1 by simp, map_smul, smul_eq_mul] at h'
  refine (repHalfBraiding_apply π (Basis.singleton PUnit ℚ)
    (VecG.single ℚ 1 (Multiplicative.ofAdd 1)) _ _ PUnit.unit PUnit.unit).trans
      ((if_pos rfl).trans ?_)
  change (Basis.singleton PUnit ℚ).repr (π (Multiplicative.ofAdd 1)⁻¹
    ((Basis.singleton PUnit ℚ) PUnit.unit)) PUnit.unit = 1 / 2
  rw [Basis.singleton_apply, Basis.singleton_repr]
  linarith

/-- Value. The half-braiding of the central object is the one given by the representation. -/
theorem centralRep_two (π : Representation ℚ (Multiplicative ℤ) ℚ)
    (h : π (Multiplicative.ofAdd 1) 1 = 2) :
    VecG.mat (DrinfeldCenter.halfBraiding (centralRep 1 π (Basis.singleton PUnit ℚ))
      (VecG.single ℚ 1 (Multiplicative.ofAdd 1))).hom (PUnit.unit, PUnit.unit)
        (PUnit.unit, PUnit.unit) = 1 / 2 :=
  repHalfBraiding_two π h

/-- The sign character of the group of order two. -/
def sign : ℤˣ →* ℚˣ := Units.map (Int.castRingHom ℚ)

/-- The product of two matrices with one entry. -/
theorem mul_punit (A B : Matrix PUnit PUnit ℚ) : (A * B) PUnit.unit PUnit.unit =
    A PUnit.unit PUnit.unit * B PUnit.unit PUnit.unit := by
  simp [Matrix.mul_apply]

/-- Non-example. The sign representation does not give the unit object of the centre, though it has
the same underlying graded space. -/
theorem not_nonempty_iso_unit :
    ¬ Nonempty (centralRep (1 : mulCocycles₃ ℤˣ ℚˣ) (character sign) (Basis.singleton PUnit ℚ) ≅
      𝟙_ (DrinfeldCenter (VecG ℚ (1 : mulCocycles₃ ℤˣ ℚˣ)))) := by
  rintro ⟨f⟩
  obtain ⟨M, hM⟩ : ∃ M : Matrix PUnit PUnit ℚ, M = VecG.mat ((DrinfeldCenter.forget _).map f.hom) :=
    ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : Matrix PUnit PUnit ℚ, N = VecG.mat ((DrinfeldCenter.forget _).map f.inv) :=
    ⟨_, rfl⟩
  have h₁ : M * N = 1 := by
    rw [hM, hN]
    refine (VecG.mat_comp _ _).symm.trans ?_
    rw [← Functor.map_comp, Iso.hom_inv_id]
    rfl
  have h₂ : exchange (centralRep (1 : mulCocycles₃ ℤˣ ℚˣ) (character sign)
      (Basis.singleton PUnit ℚ)) (-1) PUnit.unit PUnit.unit * M PUnit.unit PUnit.unit =
      M PUnit.unit PUnit.unit *
        exchange (𝟙_ (DrinfeldCenter (VecG ℚ (1 : mulCocycles₃ ℤˣ ℚˣ)))) (-1) PUnit.unit
          PUnit.unit := by
    rw [hM]
    exact (mul_punit _ _).symm.trans ((congrArg (fun A => A PUnit.unit PUnit.unit)
      (exchange_mul_mat f.hom (-1))).trans (mul_punit _ _))
  have h₃ : -M PUnit.unit PUnit.unit = M PUnit.unit PUnit.unit := by
    rw [exchange_character, exchange_unit_apply] at h₂
    simpa [sign, unitScalar] using h₂
  have h₄ := congrArg (fun A => A PUnit.unit PUnit.unit) h₁
  simp only [mul_punit, Matrix.one_apply_eq] at h₄
  rw [show M PUnit.unit PUnit.unit = 0 by linarith, zero_mul] at h₄
  exact zero_ne_one h₄

end CentralRepSanity

end Published.TwistedDouble
