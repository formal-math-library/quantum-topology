import Canon.Skein.Representations
import Canon.RingTheory.Representation.CentralCharacter.Sanity
import Canon.Algebra.Central.DivisionRing.Trace
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Data.Nat.Prime.Int
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.RingTheory.PrincipalIdealDomain

namespace RepresentationsSanity

open Canon.Skein Polynomial
open scoped TensorProduct Matrix Topology

universe u

/-- A nontrivial module in which every nonzero vector reaches every vector is simple. -/
theorem isSimpleModule_of_forall_exists_smul {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [Nontrivial M] (h : ∀ v : M, v ≠ 0 → ∀ w : M, ∃ r : R, r • v = w) :
    IsSimpleModule R M :=
  isSimpleModule_iff_toSpanSingleton_surjective.2 ⟨inferInstance, fun v hv w => by
    obtain ⟨r, hr⟩ := h v hv w
    exact ⟨r, by simpa using hr⟩⟩

/-- In a simple module every nonzero vector reaches every vector. -/
theorem exists_smul_of_isSimpleModule {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (hM : IsSimpleModule R M) {v : M} (hv : v ≠ 0) (w : M) : ∃ r : R, r • v = w := by
  obtain ⟨r, hr⟩ := IsSimpleModule.toSpanSingleton_surjective R hv w
  exact ⟨r, by simpa using hr⟩

/-- For a free `Z`-algebra `R`, the `Frac Z`-rank of `R ⊗_Z Frac Z` (acting on the right
factor) is the `Z`-rank of `R`. -/
theorem rank_tensor_fractionRing (Z R : Type u) [CommRing Z] [IsDomain Z] [Ring R]
    [Algebra Z R] [Module.Free Z R] :
    letI : Algebra (FractionRing Z) (R ⊗[Z] FractionRing Z) :=
      Algebra.TensorProduct.rightAlgebra
    Module.rank (FractionRing Z) (R ⊗[Z] FractionRing Z) = Module.rank Z R := by
  let : Algebra (FractionRing Z) (R ⊗[Z] FractionRing Z) := Algebra.TensorProduct.rightAlgebra
  let e : (R ⊗[Z] FractionRing Z) ≃ₗ[FractionRing Z] (FractionRing Z ⊗[Z] R) :=
    { TensorProduct.comm Z R (FractionRing Z) with
      map_smul' := fun f x => by
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul r g =>
          change TensorProduct.comm Z R _ ((1 ⊗ₜ f) * (r ⊗ₜ g)) = f • (g ⊗ₜ r)
          simp [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.smul_tmul']
        | add x y hx hy =>
          simp only [LinearMap.toFun_eq_coe, RingHom.id_apply, smul_add, map_add] at hx hy ⊢
          rw [hx, hy] }
  rw [e.rank_eq, Module.rank_baseChange, Cardinal.lift_id]

/-- Swapping the factors: the `Frac Z`-rank of `R ⊗_Z Frac Z` (acting on the right factor) is the
`Frac Z`-rank of `Frac Z ⊗_Z R` (acting on the left factor), for any `Z`-algebra `R`. -/
theorem rank_tensor_comm_fractionRing (Z R : Type*) [CommRing Z] [IsDomain Z] [Ring R]
    [Algebra Z R] :
    letI : Algebra (FractionRing Z) (R ⊗[Z] FractionRing Z) :=
      Algebra.TensorProduct.rightAlgebra
    Module.rank (FractionRing Z) (R ⊗[Z] FractionRing Z) =
      Module.rank (FractionRing Z) (FractionRing Z ⊗[Z] R) := by
  let : Algebra (FractionRing Z) (R ⊗[Z] FractionRing Z) := Algebra.TensorProduct.rightAlgebra
  let e : (R ⊗[Z] FractionRing Z) ≃ₗ[FractionRing Z] (FractionRing Z ⊗[Z] R) :=
    { TensorProduct.comm Z R (FractionRing Z) with
      map_smul' := fun f x => by
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul r g =>
          change TensorProduct.comm Z R _ ((1 ⊗ₜ f) * (r ⊗ₜ g)) = f • (g ⊗ₜ r)
          simp [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.smul_tmul']
        | add x y hx hy =>
          simp only [LinearMap.toFun_eq_coe, RingHom.id_apply, smul_add, map_add] at hx hy ⊢
          rw [hx, hy] }
  exact e.rank_eq

/-- Reindexing a square matrix along a permutation `e` of `Fin n` is conjugation by the
permutation matrix of `e.symm`. -/
theorem exists_reindex_eq_conj {k : Type*} [Field k] {n : ℕ} (e : Fin n ≃ Fin n) :
    ∃ u : (Matrix (Fin n) (Fin n) k)ˣ, ∀ M : Matrix (Fin n) (Fin n) k,
      Matrix.reindexAlgEquiv k k e M =
        (u : Matrix (Fin n) (Fin n) k) * M * (↑u⁻¹ : Matrix (Fin n) (Fin n) k) := by
  refine ⟨⟨e.symm.toPEquiv.toMatrix, e.toPEquiv.toMatrix, ?_, ?_⟩, fun M => ?_⟩
  · rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, Equiv.symm_trans_self,
      Equiv.toPEquiv_refl, PEquiv.toMatrix_refl]
  · rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, Equiv.self_trans_symm,
      Equiv.toPEquiv_refl, PEquiv.toMatrix_refl]
  · simp only [Units.inv_mk, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv,
      Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_submatrix,
      Function.comp_id, Function.id_comp]

/-- `M₂(ℚ)`. -/
abbrev M2 : Type := Matrix (Fin 2) (Fin 2) ℚ

/-- The defining representation `M₂(ℚ) → M₂(ℚ)`, `n = 2` (FKL unicity §2.2, pdf p. 5: the
Wedderburn isomorphism `R ≅ M_n(k)`). -/
def defRep : KRepresentation ℚ M2 := ⟨2, two_pos, AlgHom.id ℚ M2⟩

/-- The unipotent matrix `[[1, 1], [0, 1]]`, a non-central unit of `M₂(ℚ)`. -/
def unip : M2ˣ where
  val := !![1, 1; 0, 1]
  inv := !![1, -1; 0, 1]
  val_inv := by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num
  inv_val := by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num

/-- Conjugation `r ↦ u r u⁻¹` by `unip`. -/
def conjHom : M2 →ₐ[ℚ] M2 where
  toFun r := (unip : M2) * r * ↑unip⁻¹
  map_one' := by simp
  map_mul' a b := by simp [mul_assoc]
  map_zero' := by simp
  map_add' a b := by simp [mul_add, add_mul]
  commutes' c := by rw [← Algebra.commutes, mul_assoc, Units.mul_inv, mul_one]

/-- The defining representation conjugated by `unip`. -/
def conjRep : KRepresentation ℚ M2 := ⟨2, two_pos, conjHom⟩

/-- The scalar representation `ℚ → M₂(ℚ)`, `c ↦ c·I`: two copies of the trivial one. -/
def scalarRep : KRepresentation ℚ ℚ := ⟨2, two_pos, Algebra.ofId ℚ M2⟩

/-- The one-dimensional representation of `ℚ[X]` sending `X` to `c`. -/
noncomputable def evalRep (c : ℚ) : KRepresentation ℚ ℚ[X] :=
  ⟨1, one_pos, aeval (algebraMap ℚ (Matrix (Fin 1) (Fin 1) ℚ) c)⟩

/-- `X ↦ c` sends `X` to `c·I`. -/
theorem evalRep_apply_X (c : ℚ) :
    (evalRep c).toAlgHom X =
      algebraMap ℚ (Matrix (Fin (evalRep c).dim) (Fin (evalRep c).dim) ℚ) c :=
  aeval_X (R := ℚ) (algebraMap ℚ (Matrix (Fin 1) (Fin 1) ℚ) c)

/-- The forgetful map to the library's original carrier `Algebra.MatrixRepresentation`
(`Canon.RingTheory.Representation.CentralCharacter`), `ρ ↦ ⟨ρ.dim, ρ.dim_pos, ρ.toAlgHom⟩`. -/
def toMatrixRep {k R : Type*} [Field k] [Ring R] [Algebra k R] (ρ : KRepresentation k R) :
    Algebra.MatrixRepresentation k R :=
  ⟨ρ.dim, ρ.dim_pos, ρ.toAlgHom⟩

/-- `M₂(ℂ)`. -/
abbrev M2C : Type := Matrix (Fin 2) (Fin 2) ℂ

/-- The defining representation `M₂(ℂ) → M₂(ℂ)`, over an algebraically closed field. -/
def defRepC : KRepresentation ℂ M2C := ⟨2, two_pos, AlgHom.id ℂ M2C⟩

/-- The one-dimensional representation of `ℂ[X]` sending `X` to `c`. -/
noncomputable def evalRepC (c : ℂ) : KRepresentation ℂ ℂ[X] :=
  ⟨1, one_pos, aeval (algebraMap ℂ (Matrix (Fin 1) (Fin 1) ℂ) c)⟩

/-- The central element `3·I` of `M₂(ℂ)`, in `Z(M₂(ℂ)) = Subalgebra.center ℂ M₂(ℂ)`. -/
def three : Subalgebra.center ℂ M2C :=
  ⟨algebraMap ℂ M2C 3, Subalgebra.mem_center_iff.2 fun A => (Algebra.commutes 3 A).symm⟩

/-- `X`, as an element of `Z(ℂ[X]) = Subalgebra.center ℂ ℂ[X]`. -/
noncomputable def centerX : Subalgebra.center ℂ ℂ[X] :=
  ⟨X, Subalgebra.mem_center_iff.2 fun g => mul_comm g X⟩

/-- `c ↦ c·I`, an isomorphism of `ℚ` onto the centre of `M₂(ℚ)`. -/
noncomputable def centerEquiv : ℚ ≃+* Subring.center M2 :=
  RingEquiv.ofBijective ((Matrix.scalar (Fin 2)).codRestrict (Subring.center M2) fun c =>
      Subring.mem_center_iff.2 fun A => (Matrix.scalar_commute c (Commute.all c) A).symm.eq)
    ⟨fun a b h => by simpa using congrArg (fun z : Subring.center M2 => (z : M2) 0 0) h,
      fun z => by
        have hz : (z : M2) ∈ Set.center M2 := z.2
        rw [Matrix.center_eq_range] at hz
        obtain ⟨c, hc⟩ := hz
        exact ⟨c, Subtype.ext hc⟩⟩

instance : IsDomain (Subring.center M2) := MulEquiv.isDomain ℚ centerEquiv.symm.toMulEquiv

/-- A basis of `M₂(ℚ)` over its centre: the matrix units. -/
noncomputable def centerBasis : Module.Basis (Fin 2 × Fin 2) (Subring.center M2) M2 :=
  (Matrix.stdBasis ℚ (Fin 2) (Fin 2)).mapCoeffs centerEquiv fun c x => by
    change Matrix.scalar (Fin 2) c * x = c • x
    rw [Matrix.smul_eq_diagonal_mul]; rfl

/-- `c ↦ c`, an isomorphism of `ℚ` onto its centre. -/
def ratCenterEquiv : ℚ ≃+* Subring.center ℚ :=
  Subring.topEquiv.symm.trans (RingEquiv.subringCongr (Subring.center_eq_top ℚ).symm)

/-- The basis `{1}` of `ℚ` over its centre. -/
noncomputable def ratCenterBasis : Module.Basis Unit (Subring.center ℚ) ℚ :=
  (Module.Basis.singleton Unit ℚ).mapCoeffs ratCenterEquiv fun _ _ => rfl

/-- The maximal ideal `(p)` of `ℤ`. -/
def intPoint (p : ℕ) (hp : p.Prime) : MaximalSpectrum ℤ :=
  ⟨Ideal.span {(p : ℤ)},
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hp).irreducible⟩

/-- The zero ring has no `k`-representation, for any field `k`:
`ρ(1) = ρ(0)` forces `I_n = 0`, impossible for `n > 0`. Catches a carrier allowing `n = 0`.
Catalogue: qt-def-representation-of-an-algebra--skein-flat. -/
theorem isEmpty_kRepresentation_punit (k : Type u) [Field k] :
    IsEmpty (KRepresentation k PUnit) := by
  refine ⟨fun ρ => ?_⟩
  have : Nonempty (Fin ρ.dim) := ⟨⟨0, ρ.dim_pos⟩⟩
  have h1 := ρ.toAlgHom.map_one
  rw [show (1 : PUnit) = 0 from rfl, map_zero] at h1
  exact zero_ne_one h1

/-- Every `k`-representation of `k` itself is the scalar embedding `c ↦ c·I_n`: the structure
map is `k`-linear and unital. Catches a structure map that is only a ring map or only `k`-linear.
Catalogue: qt-def-representation-of-an-algebra--skein-flat. -/
theorem toAlgHom_eq_ofId (k : Type u) [Field k] (ρ : KRepresentation k k) :
    ρ.toAlgHom = Algebra.ofId k (Matrix (Fin ρ.dim) (Fin ρ.dim) k) :=
  Subsingleton.elim _ _

/-- Agreement with the library's original carrier: `ρ ↦ ⟨ρ.dim, ρ.dim_pos, ρ.toAlgHom⟩` is a
bijection `KRepresentation k R → Algebra.MatrixRepresentation k R` (the two structures carry the
same three fields). Catches a field of `KRepresentation` that differs from the original's.
Catalogue: qt-def-representation-of-an-algebra--skein-flat. -/
theorem bijective_toMatrixRep {k R : Type*} [Field k] [Ring R] [Algebra k R] :
    Function.Bijective (toMatrixRep (k := k) (R := R)) :=
  ⟨fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by cases h; rfl, fun ⟨n, hn, f⟩ => ⟨⟨n, hn, f⟩, rfl⟩⟩

/-- Every one-dimensional representation is irreducible. Catches a definition
that asks for a nonzero proper invariant subspace (inverted test) or that forgets the `R`-action
and never sees irreducibility in dimension `1` over a non-field `R`.
Catalogue: qt-def-irreducible-representation--skein-flat. -/
theorem isIrreducible_of_dim_eq_one {k R : Type u} [Field k] [Ring R] [Algebra k R]
    (ρ : KRepresentation k R) (h : ρ.dim = 1) : ρ.IsIrreducible := by
  obtain ⟨n, hn, f⟩ := ρ
  dsimp only at h
  subst h
  letI : Module R (Fin 1 → k) := Module.compHom _ f.toRingHom
  refine isSimpleModule_of_forall_exists_smul fun v hv w => ⟨algebraMap k R (w 0 / v 0), ?_⟩
  have h0 : v 0 ≠ 0 := fun h0 => hv (funext fun i => by rwa [Subsingleton.elim i 0])
  funext i
  rw [Subsingleton.elim i 0]
  change (f (algebraMap k R _) *ᵥ v) 0 = w 0
  simp [Matrix.algebraMap_eq_diagonal, Matrix.mulVec_diagonal, h0]

/-- The representations `X ↦ c` of `ℚ[X]` are irreducible.
Catalogue: qt-def-irreducible-representation--skein-flat. -/
theorem isIrreducible_evalRep (c : ℚ) : (evalRep c).IsIrreducible :=
  isIrreducible_of_dim_eq_one _ rfl

/-- The representations `X ↦ c` of `ℂ[X]` are irreducible.
Catalogue: qt-def-irreducible-representation--skein-flat. -/
theorem isIrreducible_evalRepC (c : ℂ) : (evalRepC c).IsIrreducible :=
  isIrreducible_of_dim_eq_one _ rfl

/-- The defining representation of `M₂(K)`, for any field `K`, is irreducible. Catches a
definition that tests simplicity of `Kⁿ` as a bare `K`-vector space (forgetting `R`), under which
`K²` is reducible.
Catalogue: qt-def-irreducible-representation--skein-flat. -/
theorem isIrreducible_id_matrix (K : Type) [Field K] :
    (⟨2, two_pos, AlgHom.id K (Matrix (Fin 2) (Fin 2) K)⟩ :
      KRepresentation K (Matrix (Fin 2) (Fin 2) K)).IsIrreducible := by
  show @IsSimpleModule (Matrix (Fin 2) (Fin 2) K) _ (Fin 2 → K) _
    (Module.compHom _ (AlgHom.id K (Matrix (Fin 2) (Fin 2) K)).toRingHom)
  let : Module (Matrix (Fin 2) (Fin 2) K) (Fin 2 → K) :=
    Module.compHom _ (AlgHom.id K (Matrix (Fin 2) (Fin 2) K)).toRingHom
  refine isSimpleModule_of_forall_exists_smul fun v hv w => ?_
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  refine ⟨Matrix.of fun a b => if b = i then w a / v i else 0, funext fun a => ?_⟩
  change (Matrix.of (fun a b => if b = i then w a / v i else 0) *ᵥ v) a = w a
  simp [Matrix.mulVec, dotProduct, hi]

/-- The defining representation of `M₂(ℚ)` is irreducible.
Catalogue: qt-def-irreducible-representation--skein-flat. -/
theorem isIrreducible_defRep : defRep.IsIrreducible := isIrreducible_id_matrix ℚ

/-- The defining representation of `M₂(ℂ)` is irreducible.
Catalogue: qt-def-irreducible-representation--skein-flat. -/
theorem isIrreducible_defRepC : defRepC.IsIrreducible := isIrreducible_id_matrix ℂ

/-- The scalar representation `c ↦ c·I` of `ℚ` on `ℚ²` is NOT irreducible: the line `ℚ × 0` is
invariant. Catches a definition by complete reducibility (`IsSemisimpleModule`) or by mere
nonvanishing. Catalogue: qt-def-irreducible-representation--skein-flat. -/
theorem not_isIrreducible_scalarRep : ¬ scalarRep.IsIrreducible := by
  intro h
  change @IsSimpleModule ℚ _ (Fin 2 → ℚ) _ (Module.compHom _ (Algebra.ofId ℚ M2).toRingHom) at h
  letI : Module ℚ (Fin 2 → ℚ) := Module.compHom _ (Algebra.ofId ℚ M2).toRingHom
  obtain ⟨r, hr⟩ := exists_smul_of_isSimpleModule h (v := (Pi.single 0 1 : Fin 2 → ℚ))
    (by simp) (Pi.single 1 1)
  have h1 := congrFun hr 1
  change (algebraMap ℚ M2 r *ᵥ Pi.single 0 1) 1 =
    (Pi.single (1 : Fin 2) (1 : ℚ) : Fin 2 → ℚ) 1 at h1
  simp [Matrix.algebraMap_eq_diagonal, Matrix.mulVec_diagonal] at h1

/-- Agreement with the library's original carrier: `ρ` is irreducible exactly when its structure
map is irreducible in the sense of `AlgHom.IsIrreducibleMatrix` (`kⁿ` is nonzero and its only
`ρ(R)`-invariant `k`-subspaces are `0` and `kⁿ`). Catches any irreducibility test other than
simplicity of `kⁿ` as an `R`-module.
Catalogue: qt-def-irreducible-representation--skein-flat. -/
theorem isIrreducible_iff_isIrreducibleMatrix {k R : Type*} [Field k] [Ring R] [Algebra k R]
    (ρ : KRepresentation k R) : ρ.IsIrreducible ↔ ρ.toAlgHom.IsIrreducibleMatrix := by
  let : Module R (Fin ρ.dim → k) := Module.compHom _ ρ.toAlgHom.toRingHom
  have hsmul : ∀ (r : R) (v : Fin ρ.dim → k), r • v = ρ.toAlgHom r *ᵥ v := fun _ _ => rfl
  have hinv : ∀ W : Submodule k (Fin ρ.dim → k),
      ((Matrix.toLinAlgEquiv' : Matrix (Fin ρ.dim) (Fin ρ.dim) k ≃ₐ[k] _).toAlgHom.comp
        ρ.toAlgHom).IsInvariantSubmodule W ↔ ∀ r : R, ∀ v ∈ W, ρ.toAlgHom r *ᵥ v ∈ W :=
    fun W => (AlgHom.isInvariantSubmodule_iff _ W).trans
      (forall_congr' fun r => Module.End.mem_invtSubmodule _)
  refine Iff.trans ?_ (AlgHom.isIrreducible_iff _).symm
  change IsSimpleModule R (Fin ρ.dim → k) ↔ _ ∧ _
  constructor
  · intro hs
    refine ⟨IsSimpleModule.nontrivial R _, fun W hW => ?_⟩
    let N : Submodule R (Fin ρ.dim → k) :=
      { carrier := W
        add_mem' := W.add_mem
        zero_mem' := W.zero_mem
        smul_mem' := fun r v hv => by rw [hsmul]; exact (hinv W).1 hW r v hv }
    rcases eq_bot_or_eq_top N with h0 | h1
    · left; ext v
      exact (SetLike.ext_iff.mp h0 v).trans ((Submodule.mem_bot R).trans (Submodule.mem_bot k).symm)
    · right; ext v
      exact iff_of_true ((SetLike.ext_iff.mp h1 v).mpr Submodule.mem_top) Submodule.mem_top
  · rintro ⟨hV, h⟩
    have : Nontrivial (Submodule R (Fin ρ.dim → k)) := (Submodule.nontrivial_iff R).mpr hV
    refine (isSimpleModule_iff R _).mpr { eq_bot_or_eq_top := fun N => ?_ }
    let W : Submodule k (Fin ρ.dim → k) :=
      { carrier := N
        add_mem' := N.add_mem
        zero_mem' := N.zero_mem
        smul_mem' := fun c v hv => by
          have : algebraMap k R c • v ∈ N := N.smul_mem _ hv
          rwa [hsmul, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
            Matrix.one_mulVec] at this }
    rcases h W ((hinv W).2 fun r v hv => by rw [← hsmul]; exact N.smul_mem r hv) with h0 | h1
    · left; ext v
      exact (SetLike.ext_iff.mp h0 v).trans ((Submodule.mem_bot k).trans (Submodule.mem_bot R).symm)
    · right; ext v
      exact iff_of_true ((SetLike.ext_iff.mp h1 v).mpr Submodule.mem_top) Submodule.mem_top

/-- The conjugate `u ρ u⁻¹` of the defining representation by the non-central unit
`u = [[1, 1], [0, 1]]` is equivalent to it. Catches a definition by equality of the
(reindexed) homomorphisms, which misses conjugation.
Catalogue: qt-def-equivalent-representations--skein-flat. -/
theorem equivalent_conjRep : KRepresentation.Equivalent conjRep defRep :=
  ⟨rfl, unip, fun r => by ext i j; rfl⟩

/-- `X ↦ 0` and `X ↦ 1` are NOT equivalent, though both are one-dimensional. Catches a
definition that compares only the dimensions (an invariant, not the conjugacy).
Catalogue: qt-def-equivalent-representations--skein-flat. -/
theorem not_equivalent_evalRep : ¬ KRepresentation.Equivalent (evalRep 0) (evalRep 1) := by
  rintro ⟨h, x, hx⟩
  have h1 := hx X
  rw [evalRep_apply_X, evalRep_apply_X, map_zero, map_zero, map_one, mul_one, Units.mul_inv] at h1
  have : Nonempty (Fin (evalRep 1).dim) := ⟨⟨0, (evalRep 1).dim_pos⟩⟩
  exact zero_ne_one h1

/-- Agreement with the library's original carrier: `ρ₁` and `ρ₂` are equivalent exactly when
their images in `Algebra.MatrixRepresentation` are, although the original conjugates by a
rectangular matrix with a two-sided inverse, which forces equal dimensions. Catches an
equivalence by dimension alone or without conjugation.
Catalogue: qt-def-equivalent-representations--skein-flat. -/
theorem equivalent_iff_equivalent_toMatrixRep {k R : Type*} [Field k] [Ring R] [Algebra k R]
    (ρ₁ ρ₂ : KRepresentation k R) :
    ρ₁.Equivalent ρ₂ ↔ (toMatrixRep ρ₁).Equivalent (toMatrixRep ρ₂) := by
  obtain ⟨n, hn, f⟩ := ρ₁
  obtain ⟨m, hm, g⟩ := ρ₂
  constructor
  · rintro ⟨h, x, hx⟩
    obtain rfl : n = m := h
    exact (MatrixRepresentationSanity.equivalent_iff_matrixEquivalent hn hm f g).mpr ⟨x, fun r => by
      simpa only [finCongr_refl, Matrix.reindexAlgEquiv_refl, AlgEquiv.coe_refl, id] using hx r⟩
  · intro h
    obtain rfl : n = m := MatrixRepresentationSanity.Equivalent.dim_eq h
    obtain ⟨x, hx⟩ := (MatrixRepresentationSanity.equivalent_iff_matrixEquivalent hn hm f g).mp h
    exact ⟨rfl, x, fun r => by
      simpa only [finCongr_refl, Matrix.reindexAlgEquiv_refl, AlgEquiv.coe_refl, id] using hx r⟩

/-- The central character of the defining representation of `M₂(ℂ)` sends `3·I` to `3`. Catches
the trace (`6`), the determinant (`9`) or an off-diagonal entry (`0`) in place of the scalar.
Catalogue: qt-def-central-character-2--skein-flat. -/
theorem centralCharacter_defRep_three :
    defRepC.centralCharacter isIrreducible_defRepC three = 3 := by
  show (algebraMap ℂ M2C 3) 0 0 = 3
  simp [Matrix.algebraMap_matrix_apply]

/-- `χ_ρ` is the `k`-algebra map whose `algebraMap` recovers `ρ` on the centre: `ρ(z) = χ_ρ(z)·I`
for every `z ∈ Z(M₂(ℂ))` under the defining representation (the source's defining property,
equation (2.2)). Catches any read-off other than the scalar.
Catalogue: qt-def-central-character-2--skein-flat. -/
theorem defRep_apply_center (z : Subalgebra.center ℂ M2C) :
    defRepC.toAlgHom (z : M2C) =
      algebraMap ℂ M2C (defRepC.centralCharacter isIrreducible_defRepC z) := by
  show (z : M2C) = algebraMap ℂ M2C ((z : M2C) 0 0)
  have hz : (z : M2C) ∈ Set.center M2C := z.2
  rw [Matrix.center_eq_range] at hz
  obtain ⟨c, hc⟩ := hz
  rw [← hc]
  ext i j
  simp [Matrix.algebraMap_matrix_apply, Matrix.scalar_apply, Matrix.diagonal_apply]

/-- The central character of `X ↦ c` on `ℂ[X]` (commutative, so `Z = ℂ[X]`) sends `X` to `c`.
A `ℂ`-algebra map `ℂ[X] → ℂ` may send `X` anywhere, so the type does not force this value.
Catches a read-off at the unit `ρ(1)` or at a fixed element instead of at `z`.
Catalogue: qt-def-central-character-2--skein-flat. -/
theorem centralCharacter_evalRep_X (c : ℂ) :
    (evalRepC c).centralCharacter (isIrreducible_evalRepC c) centerX = c := by
  show (aeval (algebraMap ℂ (Matrix (Fin 1) (Fin 1) ℂ) c) X) 0 0 = c
  simp [Matrix.algebraMap_matrix_apply]

/-- Agreement with the library's original carrier: the central character of `ρ` is
`AlgHom.centralCharacter` of its structure map (the irreducibility proof `hρ'` is the one
`isIrreducible_iff_isIrreducibleMatrix` gives). Catches any read-off of `χ_ρ(z)` other than the
scalar `c` with `ρ(z) = c·Id_n`.
Catalogue: qt-def-central-character-2--skein-flat. -/
theorem centralCharacter_eq_algHom_centralCharacter {k R : Type*} [Field k] [IsAlgClosed k]
    [Ring R] [Algebra k R] (ρ : KRepresentation k R) (hρ : ρ.IsIrreducible)
    (hρ' : ρ.toAlgHom.IsIrreducibleMatrix) :
    ρ.centralCharacter hρ = ρ.toAlgHom.centralCharacter hρ' := by
  ext z
  show ρ.toAlgHom (z : R) ⟨0, ρ.dim_pos⟩ ⟨0, ρ.dim_pos⟩ = _
  rw [MatrixRepresentationSanity.apply_eq_centralCharacter_smul_one ρ.toAlgHom hρ' z]
  simp

/-- The classes of `X ↦ 0` and `X ↦ 1` in `Irrep_ℚ(ℚ[X])` are distinct (an explicit pair of
terms). Catches a quotient by an invariant (the dimension) instead of by equivalence.
Catalogue: qt-not-irrep-k-r-set-of-equivalence-classes-of-irreducible-k-repres--skein-flat. -/
theorem irrep_evalRep_ne :
    (Quot.mk _ ⟨evalRep 0, isIrreducible_evalRep 0⟩ : Irrep ℚ ℚ[X]) ≠
      Quot.mk _ ⟨evalRep 1, isIrreducible_evalRep 1⟩ := by
  intro h
  have key : ∀ ρ₁ ρ₂ : {ρ : KRepresentation ℚ ℚ[X] // ρ.IsIrreducible},
      KRepresentation.Equivalent ρ₁.1 ρ₂.1 → (ρ₁.1.toAlgHom X = 0) = (ρ₂.1.toAlgHom X = 0) := by
    rintro ρ₁ ρ₂ ⟨hd, x, hx⟩
    refine propext ?_
    rw [← EmbeddingLike.map_eq_zero_iff (f := Matrix.reindexAlgEquiv ℚ ℚ (finCongr hd)), hx X,
      Units.mul_left_eq_zero, Units.mul_right_eq_zero]
  have := congrArg (Quot.lift (fun ρ : {ρ : KRepresentation ℚ ℚ[X] // ρ.IsIrreducible} =>
    ρ.1.toAlgHom X = 0) key) h
  have hne : Nonempty (Fin (evalRep 1).dim) := ⟨⟨0, (evalRep 1).dim_pos⟩⟩
  simp [evalRep_apply_X] at this

/-- The zero ring has no irreducible representation: `Irrep_ℚ(0) = ∅`. Catches a carrier
allowing `n = 0` (the zero representation of the zero ring).
Catalogue: qt-not-irrep-k-r-set-of-equivalence-classes-of-irreducible-k-repres--skein-flat. -/
theorem isEmpty_irrep_punit : IsEmpty (Irrep ℚ PUnit) := by
  refine ⟨fun c => ?_⟩
  obtain ⟨⟨ρ, -⟩⟩ := c
  have : Nonempty (Fin ρ.dim) := ⟨⟨0, ρ.dim_pos⟩⟩
  have h1 := ρ.toAlgHom.map_one
  rw [show (1 : PUnit) = 0 from rfl, map_zero] at h1
  exact zero_ne_one h1

/-- Agreement with the library's original carrier: `Irrep k R ≃ Algebra.Irrep k R`, by an
equivalence sending the class of `ρ` to the class of `⟨ρ.dim, ρ.dim_pos, ρ.toAlgHom⟩` (built from
`bijective_toMatrixRep`, `isIrreducible_iff_isIrreducibleMatrix` and
`equivalent_iff_equivalent_toMatrixRep`). Catches a quotient by any relation other than
equivalence.
Catalogue: qt-not-irrep-k-r-set-of-equivalence-classes-of-irreducible-k-repres--skein-flat. -/
theorem exists_irrep_equiv (k R : Type*) [Field k] [Ring R] [Algebra k R] :
    ∃ e : Irrep k R ≃ Algebra.Irrep k R, ∀ ρ : {ρ : KRepresentation k R // ρ.IsIrreducible},
      e (Quot.mk _ ρ) =
        Quot.mk _ ⟨toMatrixRep ρ.1, (isIrreducible_iff_isIrreducibleMatrix ρ.1).1 ρ.2⟩ :=
  ⟨Quot.congr ((Equiv.ofBijective _ bijective_toMatrixRep).subtypeEquiv
      isIrreducible_iff_isIrreducibleMatrix)
    fun ρ₁ ρ₂ => equivalent_iff_equivalent_toMatrixRep ρ₁.1 ρ₂.1, fun _ => rfl⟩

/-- `dim_Z M₂(ℚ)` is the rank (`Module.rank`) of `M₂(ℚ)` over its centre: tensoring with `Frac Z`
changes nothing for a free module. Catches a rank over the wrong ring (the centre tensored with
`Frac Z`, of rank `1`).
Catalogue: qt-def-dimension-of-an-algebra-over-its-center--skein-flat. -/
theorem rankOverCenter_eq_rank :
    rankOverCenter M2 = Module.rank (Subring.center M2) M2 := by
  have : Module.Free (Subring.center M2) M2 := Module.Free.of_basis centerBasis
  exact rank_tensor_fractionRing _ _

/-- `dim_Z M₂(ℚ)` is the natural-number rank of `M₂(ℚ)` over its centre, cast to a cardinal.
Catalogue: qt-def-dimension-of-an-algebra-over-its-center--skein-flat. -/
theorem rankOverCenter_eq_finrank :
    rankOverCenter M2 = Module.finrank (Subring.center M2) M2 := by
  have : Module.Free (Subring.center M2) M2 := Module.Free.of_basis centerBasis
  have : Module.Finite (Subring.center M2) M2 := Module.Finite.of_basis centerBasis
  rw [rankOverCenter_eq_rank, Module.finrank_eq_rank]

/-- `dim_Z M₂(ℚ) = 4 = 2²`. Catches the PI degree `2` in place of the dimension.
Catalogue: qt-def-dimension-of-an-algebra-over-its-center--skein-flat. -/
theorem rankOverCenter_matrix : rankOverCenter M2 = 4 := by
  rw [rankOverCenter_eq_rank, rank_eq_card_basis centerBasis]
  simp

/-- A field has dimension `1` over its centre: `dim_Z ℚ = 1` (the degenerate case of the notion).
Catalogue: qt-def-dimension-of-an-algebra-over-its-center--skein-flat. -/
theorem rankOverCenter_rat : rankOverCenter ℚ = 1 := by
  have : Module.Free (Subring.center ℚ) ℚ := Module.Free.of_basis ratCenterBasis
  rw [rankOverCenter, rank_tensor_fractionRing, rank_eq_card_basis ratCenterBasis]
  simp

/-- Agreement with the library's original carrier: `rankOverCenter R` is `Ring.rankOverCenter R`
(`Canon.Algebra.Central.DivisionRing.Trace`), the same rank with the factors of the tensor
product swapped. Catches a tensor product other than `R ⊗_Z Frac Z`.
Catalogue: qt-def-dimension-of-an-algebra-over-its-center--skein-flat. -/
theorem rankOverCenter_eq_ring_rankOverCenter (R : Type*) [Ring R]
    [IsDomain (Subring.center R)] : rankOverCenter R = Ring.rankOverCenter R :=
  rank_tensor_comm_fractionRing _ _

/-- `U_c` is the complement of the zero locus `V(c)` in `MaxSpec C`, read through
`MaximalSpectrum.toPrimeSpectrum`. This guards against using the zero locus in place of its
complement.
Catalogue: qt-con-zariski-topology-pulled-back-to-a-hom-space-via-maxspec--skein-flat. -/
theorem maxSpecBasicOpen_eq_compl_zeroLocus {C : Type u} [CommRing C] (c : C) :
    maxSpecBasicOpen c =
      MaximalSpectrum.toPrimeSpectrum ⁻¹' (PrimeSpectrum.zeroLocus {c})ᶜ := by
  rw [maxSpecBasicOpen, PrimeSpectrum.basicOpen_eq_zeroLocus_compl]

/-- In `MaxSpec ℤ`, `(3) ∈ U_2` and `(2) ∉ U_2`. Catches the zero locus in place of the open.
Catalogue: qt-con-zariski-topology-pulled-back-to-a-hom-space-via-maxspec--skein-flat. -/
theorem maxSpecBasicOpen_two :
    intPoint 3 Nat.prime_three ∈ maxSpecBasicOpen (2 : ℤ) ∧
      intPoint 2 Nat.prime_two ∉ maxSpecBasicOpen (2 : ℤ) := by
  simp [maxSpecBasicOpen, intPoint, MaximalSpectrum.toPrimeSpectrum, Ideal.mem_span_singleton]

/-- Evaluation at `1` lies in `V_X` and evaluation at `0` does not. Catches `f(c) = 0` in place
of `f(c) ≠ 0`.
Catalogue: qt-con-zariski-topology-pulled-back-to-a-hom-space-via-maxspec--skein-flat. -/
theorem algHomBasicOpen_X :
    (aeval (1 : ℚ) : ℚ[X] →ₐ[ℚ] ℚ) ∈ algHomBasicOpen (X : ℚ[X]) ∧
      (aeval (0 : ℚ) : ℚ[X] →ₐ[ℚ] ℚ) ∉ algHomBasicOpen (X : ℚ[X]) := by
  simp [algHomBasicOpen]

/-- `η(ev₁) = ker(ev₁)` contains `X - 1` and not `X`. Catches a map `η` that does not send `f`
to its own kernel.
Catalogue: qt-con-zariski-topology-pulled-back-to-a-hom-space-via-maxspec--skein-flat. -/
theorem algHomToMaximalSpectrum_aeval_one :
    X - Polynomial.C 1 ∈ (algHomToMaximalSpectrum ℚ (aeval (1 : ℚ))).asIdeal ∧
      X ∉ (algHomToMaximalSpectrum ℚ (aeval (1 : ℚ))).asIdeal := by
  simp only [algHomToMaximalSpectrum, RingHom.mem_ker]
  simp

/-- `V_c` is the pull-back of `U_c` along `η : f ↦ ker f` (the source's construction). Catches a
mismatch between the two opens (either one replaced by its closed complement), or an `η` that is
not `f ↦ ker f`.
Catalogue: qt-con-zariski-topology-pulled-back-to-a-hom-space-via-maxspec--skein-flat. -/
theorem mem_algHomBasicOpen_iff {k C : Type u} [Field k] [CommRing C] [Algebra k C]
    (f : C →ₐ[k] k) (c : C) :
    f ∈ algHomBasicOpen c ↔ algHomToMaximalSpectrum k f ∈ maxSpecBasicOpen c := by
  simp [algHomBasicOpen, maxSpecBasicOpen, algHomToMaximalSpectrum,
    MaximalSpectrum.toPrimeSpectrum, RingHom.mem_ker]

/-- The topology on `Hom_{ℚ-Alg}(ℚ[X], ℚ)` is the one induced along `η` from `MaxSpec ℚ[X]`.
Catches any other topology (the discrete one, say).
Catalogue: qt-con-zariski-topology-pulled-back-to-a-hom-space-via-maxspec--skein-flat. -/
theorem algHomZariskiTopology_eq_induced :
    algHomZariskiTopology ℚ ℚ[X] =
      TopologicalSpace.induced (algHomToMaximalSpectrum ℚ) MaximalSpectrum.zariskiTopology :=
  rfl

/-- The `V_c` generate the Zariski topology of `Hom_{k-Alg}(C, k)` (the notion's
characterisation). Catches the discrete or the indiscrete topology, and an `η` other than
`f ↦ ker f`.
Catalogue: qt-con-zariski-topology-pulled-back-to-a-hom-space-via-maxspec--skein-flat. -/
theorem algHomZariskiTopology_eq_generateFrom (k C : Type u) [Field k] [CommRing C]
    [Algebra k C] :
    algHomZariskiTopology k C =
      TopologicalSpace.generateFrom (Set.range (algHomBasicOpen (k := k) (C := C))) := by
  rw [algHomZariskiTopology, MaximalSpectrum.zariskiTopology, induced_compose,
    PrimeSpectrum.isTopologicalBasis_basic_opens.eq_generateFrom, induced_generateFrom_eq,
    ← Set.range_comp]
  congr 1

/-- Each `V_c` is open in the Zariski topology of `Hom_{k-Alg}(C, k)`.
Catalogue: qt-con-zariski-topology-pulled-back-to-a-hom-space-via-maxspec--skein-flat. -/
theorem isOpen_algHomBasicOpen {k C : Type u} [Field k] [CommRing C] [Algebra k C] (c : C) :
    IsOpen[algHomZariskiTopology k C] (algHomBasicOpen c) := by
  rw [algHomZariskiTopology_eq_generateFrom]
  exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨c, rfl⟩

/-- The point `ev₀` is not open in `Hom_{ℚ-Alg}(ℚ[X], ℚ)`: a nonempty Zariski open set contains
infinitely many evaluations. Catches the discrete topology in place of the Zariski one.
Catalogue: qt-con-zariski-topology-pulled-back-to-a-hom-space-via-maxspec--skein-flat. -/
theorem not_isOpen_singleton_aeval_zero :
    ¬ IsOpen[algHomZariskiTopology ℚ ℚ[X]] {(aeval (0 : ℚ) : ℚ[X] →ₐ[ℚ] ℚ)} := by
  intro h
  obtain ⟨t, ht, hts⟩ := isOpen_induced_iff.mp h
  obtain ⟨u, hu, hut⟩ := isOpen_induced_iff.mp ht
  obtain ⟨S, hS⟩ := (PrimeSpectrum.isOpen_iff u).mp hu
  have mem : ∀ f : ℚ[X] →ₐ[ℚ] ℚ, f ∈ ({aeval 0} : Set (ℚ[X] →ₐ[ℚ] ℚ)) ↔ ∃ p ∈ S, f p ≠ 0 := by
    intro f
    rw [← hts, Set.mem_preimage, ← hut, Set.mem_preimage, ← Set.notMem_compl_iff, hS,
      PrimeSpectrum.mem_zeroLocus, Set.not_subset]
    simp [algHomToMaximalSpectrum, MaximalSpectrum.toPrimeSpectrum, RingHom.mem_ker]
  obtain ⟨p, hpS, hp0⟩ := (mem (aeval 0)).mp (Set.mem_singleton _)
  have hpX : p * X ≠ 0 := mul_ne_zero (fun h => hp0 (by simp [h])) X_ne_zero
  obtain ⟨a, ha⟩ : ∃ a : ℚ, (p * X).eval a ≠ 0 := by
    by_contra! hall
    exact hpX (Polynomial.funext fun a => by simp [hall a])
  rw [eval_mul, eval_X] at ha
  have hpa : aeval a p ≠ 0 := by
    simpa [aeval_def, eval₂_eq_eval_map] using left_ne_zero_of_mul ha
  have hin := (mem (aeval a)).mpr ⟨p, hpS, hpa⟩
  have hXa := congrArg (fun f : ℚ[X] →ₐ[ℚ] ℚ => f X) (Set.mem_singleton_iff.mp hin)
  simp only [aeval_X] at hXa
  exact right_ne_zero_of_mul ha hXa

/-- Agreement with the library's original carrier: `η = algHomToMaximalSpectrum k` is
`AlgHom.toMaximalSpectrum k`. Catches an `η` other than `f ↦ ker f`.
Catalogue: qt-con-zariski-topology-pulled-back-to-a-hom-space-via-maxspec--skein-flat. -/
theorem algHomToMaximalSpectrum_eq_toMaximalSpectrum (k C : Type*) [Field k] [CommRing C]
    [Algebra k C] : algHomToMaximalSpectrum k (C := C) = AlgHom.toMaximalSpectrum k :=
  rfl

/-- Agreement with the library's original carrier: `algHomZariskiTopology k C` is
`AlgHom.zariskiTopology k`. Catches any topology other than the one pulled back from `MaxSpec C`.
Catalogue: qt-con-zariski-topology-pulled-back-to-a-hom-space-via-maxspec--skein-flat. -/
theorem algHomZariskiTopology_eq_zariskiTopology (k C : Type*) [Field k] [CommRing C]
    [Algebra k C] : algHomZariskiTopology k C = AlgHom.zariskiTopology k C :=
  rfl

end RepresentationsSanity
