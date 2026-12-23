import Canon.Lemmas.QuantumGroup.CompactMatrix.Isomorphism
import Canon.Lemmas.QuantumGroup.Corep.AbelianGroupMatrices
import Canon.Lemmas.QuantumGroup.Haar.CoefficientAlgebra
import Canon.Published.CompactQuantumGroup.Pushforward

/-!
# Tests for the push-forward of corepresentations

The coefficients span the algebra of coefficients. The push-forward respects composition of
morphisms, tensor products and the trivial corepresentation. Its functor is faithful, and full if
the morphism is injective. For finite abelian groups it restricts representations along a
homomorphism of groups.
-/

noncomputable section

namespace Published.CompactQuantumGroup.PushforwardSanity

open CategoryTheory MonoidalCategory CStarMinTensor CompactMatrixQuantumGroup
  CompactMatrixQuantumGroup.AbelianGroup QuantumHaar

universe u v w

variable {n m l : ℕ} {G : CompactMatrixQuantumGroup.{u} n} {H : CompactMatrixQuantumGroup.{v} m}
  {K : CompactMatrixQuantumGroup.{w} l}

/-- The coefficients of the fundamental corepresentation are the entries of the fundamental
matrix. -/
theorem coefficient_fundamental (i j : Fin n) :
    coefficientMatrix (UnitaryCorep.fundamental G) i j = fundCoefficient G i j :=
  rfl

/-- The comultiplication on the coefficients. -/
theorem comul_coefficient (V : UnitaryCorep G) (i j : Fin V.dim) :
    G.comul (coefficientMatrix V i j) =
      ∑ k, tmul (coefficientMatrix V i k : G.carrier) (coefficientMatrix V k j : G.carrier) :=
  V.comul_mat i j

/-- The coefficients of the finite-dimensional unitary corepresentations span the algebra of
coefficients. -/
theorem span_coefficient (hn : 0 < n) :
    Submodule.span ℂ {a : G.coefficientAlgebra | ∃ (V : UnitaryCorep G) (i j : Fin V.dim),
      coefficientMatrix V i j = a} = ⊤ := by
  have hu : IsUnit G.fund := Unitary.isUnit_coe (U := ⟨_, G.fund_mem_unitary⟩)
  have hbar : IsUnit (G.fund.map star) := isUnit_map_star_of_transpose G.isUnit_transpose
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨h, hh, -, hl⟩ := exists_haar (dense_coeffSpan G.comul_fund G.dense_adjoin)
    (dense_span_inl_mul_comul G.comul_fund hu hbar G.dense_adjoin)
    (dense_span_inr_mul_comul G.comul_fund hu hbar G.dense_adjoin)
  have hle : G.coefficientAlgebra ≤
      coeffAlgebra hh hl (dense_goodSpan hh hl G.comul_fund hu hbar G.dense_adjoin) :=
    StarAlgebra.adjoin_le (by
      rintro _ ⟨⟨i, j⟩, rfl⟩
      exact QuantumHaar.mem_irredSpan G.comul_fund G.fund_mem_unitary i j)
  have key : irredSpan G.comul ≤ (Submodule.span ℂ {a : G.coefficientAlgebra |
      ∃ (V : UnitaryCorep G) (i j : Fin V.dim), coefficientMatrix V i j = a}).map
        G.coefficientAlgebra.subtype.toAlgHom.toLinearMap := Submodule.span_le.2 (by
    rintro _ ⟨d, v, hv, hvu, -, i, j, rfl⟩
    let V : UnitaryCorep G := ⟨d, v, hvu, hv⟩
    exact ⟨coefficientMatrix V i j, Submodule.subset_span ⟨V, i, j, rfl⟩, rfl⟩)
  refine Submodule.eq_top_iff'.2 fun a => ?_
  obtain ⟨b, hb, hab⟩ := key (hle a.2)
  exact Subtype.ext hab ▸ hb

/-- The push-forward has the same dimension and the matrix `φ (v_ij)`. -/
theorem mapCorep_mat (φ : Morphism G H) (V : UnitaryCorep G) (i j : Fin V.dim) :
    (φ.mapCorep V).dim = V.dim ∧
      (φ.mapCorep V).mat i j = (φ.toStarAlgHom (coefficientMatrix V i j) : H.carrier) :=
  ⟨rfl, rfl⟩

/-- The identity changes no corepresentation. -/
theorem mapCorep_of_id {φ : Morphism G G} (hφ : ∀ a, φ.toStarAlgHom a = a) (V : UnitaryCorep G) :
    φ.mapCorep V = V := by
  have h : (φ.mapCorep V).mat = V.mat :=
    Matrix.ext fun i j => congrArg Subtype.val (hφ (coefficientMatrix V i j))
  obtain ⟨d, v, hv, hv'⟩ := V
  exact (UnitaryCorep.mk.injEq _ _ _ _ _ _ _ _).mpr ⟨rfl, heq_of_eq h⟩

/-- Pushing forward along two morphisms is pushing forward along the composite. -/
theorem mapCorep_mapCorep {φ : Morphism G H} {ψ : Morphism H K} {χ : Morphism G K}
    (hχ : ∀ a, χ.toStarAlgHom a = ψ.toStarAlgHom (φ.toStarAlgHom a)) (V : UnitaryCorep G) :
    ψ.mapCorep (φ.mapCorep V) = χ.mapCorep V :=
  (UnitaryCorep.mk.injEq _ _ _ _ _ _ _ _).mpr ⟨rfl, heq_of_eq
    (Matrix.ext fun i j => congrArg Subtype.val (hχ (coefficientMatrix V i j)).symm)⟩

/-- The push-forward respects tensor products. -/
theorem mapCorep_tensor (φ : Morphism G H) (V W : UnitaryCorep G) :
    φ.mapCorep (V ⊗ W) = φ.mapCorep V ⊗ φ.mapCorep W :=
  (UnitaryCorep.mk.injEq _ _ _ _ _ _ _ _).mpr ⟨rfl, heq_of_eq
    (Matrix.ext fun p q => congrArg Subtype.val (map_mul φ.toStarAlgHom
      (coefficientMatrix V (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1)
      (coefficientMatrix W (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2)))⟩

/-- The push-forward of the trivial corepresentation is trivial. -/
theorem mapCorep_trivial (φ : Morphism G H) :
    φ.mapCorep (𝟙_ (UnitaryCorep G)) = 𝟙_ (UnitaryCorep H) :=
  (UnitaryCorep.mk.injEq _ _ _ _ _ _ _ _).mpr ⟨rfl, heq_of_eq
    (Matrix.ext fun (i j : Fin 1) => by
      obtain rfl := Subsingleton.elim i j
      have h : coefficientMatrix (𝟙_ (UnitaryCorep G)) i i = 1 :=
        Subtype.ext (Matrix.one_apply_eq i)
      exact (congrArg (fun a => (φ.toStarAlgHom a : H.carrier)) h).trans
        ((congrArg Subtype.val (map_one φ.toStarAlgHom)).trans (Matrix.one_apply_eq i).symm))⟩

/-- The functor leaves the matrices of the intertwiners as they are. -/
theorem functor_map (φ : Morphism G H) {V W : UnitaryCorep G} (f : V ⟶ W) :
    φ.functor.obj V = φ.mapCorep V ∧
      UnitaryCorep.Hom.matrix (φ.functor.map f) = UnitaryCorep.Hom.matrix f :=
  ⟨rfl, rfl⟩

/-- The functor preserves adjoints. -/
theorem functor_dagger (φ : Morphism G H) {V W : UnitaryCorep G} (f : V ⟶ W) :
    φ.functor.map (TensorCat.DaggerCategory.dagger f) =
      TensorCat.DaggerCategory.dagger (φ.functor.map f) :=
  rfl

/-- Different intertwiners stay different. -/
theorem functor_faithful (φ : Morphism G H) : φ.functor.Faithful :=
  ⟨fun h => UnitaryCorep.hom_ext
    (congrArg (fun t => (UnitaryCorep.Hom.matrix t)) h : _)⟩

/-- An injective morphism leads to no new intertwiners. -/
theorem functor_full {φ : Morphism G H} (hφ : Function.Injective φ.toStarAlgHom) :
    φ.functor.Full := by
  refine ⟨fun {V W} f => ?_⟩
  let T : Matrix (Fin W.dim) (Fin V.dim) ℂ :=
    UnitaryCorep.Hom.matrix (V := φ.mapCorep V) (W := φ.mapCorep W) f
  refine ⟨UnitaryCorep.homMk T (UnitaryCorep.mem_intertwiners.2 (Matrix.ext fun i j => ?_)), rfl⟩
  have h : ∑ k, algebraMap ℂ H.carrier (T i k) * φ.toStarAlgHom (coefficientMatrix V k j) =
      ∑ k, φ.toStarAlgHom (coefficientMatrix W i k) * algebraMap ℂ H.carrier (T k j) :=
    congrFun (congrFun (UnitaryCorep.Hom.comm f) i) j
  have key : ∑ k, T i k • coefficientMatrix V k j = ∑ k, T k j • coefficientMatrix W i k := by
    refine hφ (Subtype.ext ?_)
    simpa only [map_sum, map_smul, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul,
      ← Algebra.smul_def, ← Algebra.commutes] using h
  have h' := congrArg Subtype.val key
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at h'
  simp only [Matrix.mul_apply, UnitaryCorep.scalarMat, Matrix.map_apply, ← Algebra.smul_def,
    ← Algebra.commutes]
  exact h'

/-- **Restriction of representations.** Let `f : A → B` be a homomorphism of finite abelian groups,
and let `φ` pull functions back along `f`. Then the push-forward along `φ` restricts the unitary
representations of `B` to `A`: the matrix at `x` is the old one at `f x`. -/
theorem pointValue_mapCorep {A B : Type} [Fintype A] [DecidableEq A] [AddCommGroup A] [Fintype B]
    [DecidableEq B] [AddCommGroup B] {χ : Fin n → AddChar A ℂ}
    {hχ : ∀ g h, g ≠ h → ∃ i, χ i g ≠ χ i h} {ψ : Fin m → AddChar B ℂ}
    {hψ : ∀ g h, g ≠ h → ∃ i, ψ i g ≠ ψ i h} {f : A → B}
    {φ : Morphism (ofFiniteAbelian ψ hψ) (ofFiniteAbelian χ hχ)}
    (hφ : ∀ a (x : A), ((φ.toStarAlgHom a).1 : A → ℂ) x = (a.1 : B → ℂ) (f x))
    (V : UnitaryCorep (ofFiniteAbelian ψ hψ)) (x : A) :
    pointValue (φ.mapCorep V).mat x = pointValue V.mat (f x) :=
  Matrix.ext fun i j => hφ (coefficientMatrix V i j) x

end Published.CompactQuantumGroup.PushforwardSanity

end
