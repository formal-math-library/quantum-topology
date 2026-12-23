import Canon.Lemmas.ComplementaryLemmas.OperBracket.Loop
import Canon.RepresentationTheory.GeometricLanglands.KacMoody.Point
import Canon.RepresentationTheory.GeometricLanglands.Oper.Poisson
import Canon.RepresentationTheory.Lie.HarishChandraPair
import Canon.AlgebraicGeometry.DModule.Basic

universe u v

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LaurentSeries

variable (k : Type u) [Field k] (ι : Type v) [Fintype ι]

/-- The residue map `r : F ⊗̂ F°(∞Δ) → D` on polar parts, `F = k((t))^ι`: the kernel
`Σ bₙ(t₁)(t₁ - t₂)^{-n-1} dt₂` goes to `f ↦ Res_{t₂=t} ⟨k(t, t₂), f(t₂)⟩`, i.e. to the operator
`Σ (-1)^{n+1} bₙ ∂^{(n)}`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, §7.13.19, unnumbered (equation (374)).
Catalogue: rt-con-geometric-construction-central-extension-differential-operat. -/
noncomputable def diagonalResidue (b : ℕ →₀ Matrix ι ι (LaurentSeries k)) :
    Module.End k (ι → LaurentSeries k) where
  toFun f i := b.sum fun n B ↦ ((-1 : k) ^ (n + 1)) • ∑ j, B i j * hasseDeriv k n (f j)
  map_add' f g := by
    ext1 i; simp only [Finsupp.sum, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib,
      smul_add]
  map_smul' c f := by
    ext1 i
    simp only [Finsupp.sum, Pi.smul_apply, map_smul, mul_smul_comm, RingHom.id_apply,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _

/-- The left action on kernels of multiplication by `c ∈ Mat_ι(k((t)))` in `t₁`:
`c(t₁) · Σ bₙ(t₁)(t₁ - t₂)^{-n-1} dt₂ = Σ c bₙ(t₁)(t₁ - t₂)^{-n-1} dt₂`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, §7.13.19, unnumbered (equation (374)).
Catalogue: rt-con-geometric-construction-central-extension-differential-operat. -/
noncomputable def diagonalKernelMulLeft (c : Matrix ι ι (LaurentSeries k))
    (b : ℕ →₀ Matrix ι ι (LaurentSeries k)) : ℕ →₀ Matrix ι ι (LaurentSeries k) :=
  b.mapRange (c * ·) (mul_zero c)

/-- The right action on kernels of multiplication by `c ∈ Mat_ι(k((t)))` in `t₂`,
Taylor-expanded at `t₁`:
`bₙ(t₁)(t₁ - t₂)^{-n-1} c(t₂) ≡ Σ_{m ≤ n} (-1)^m bₙ ∂^{(m)}c(t₁)(t₁ - t₂)^{-(n-m)-1}`
modulo the regular kernels `F ⊗̂ F°`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, §7.13.19, unnumbered (equation (374)).
Catalogue: rt-con-geometric-construction-central-extension-differential-operat. -/
noncomputable def diagonalKernelMulRight (c : Matrix ι ι (LaurentSeries k))
    (b : ℕ →₀ Matrix ι ι (LaurentSeries k)) : ℕ →₀ Matrix ι ι (LaurentSeries k) :=
  b.sum fun n B ↦ ∑ m ∈ Finset.range (n + 1),
    Finsupp.single (n - m) (((-1 : k) ^ m) • (B * c.map (hasseDeriv k m)))

/-- The left action on kernels of `∂` in `t₁`:
`∂_{t₁}(bₙ(t₁)(t₁ - t₂)^{-n-1}) = ∂bₙ (t₁ - t₂)^{-n-1} - (n + 1) bₙ (t₁ - t₂)^{-n-2}`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, §7.13.19, unnumbered (equation (374)).
Catalogue: rt-con-geometric-construction-central-extension-differential-operat. -/
noncomputable def diagonalKernelDerivLeft (b : ℕ →₀ Matrix ι ι (LaurentSeries k)) :
    ℕ →₀ Matrix ι ι (LaurentSeries k) :=
  b.sum fun n B ↦
    Finsupp.single n (B.map (hasseDeriv k 1)) - Finsupp.single (n + 1) (((n : k) + 1) • B)

/-- The right action on kernels of `∂` (the adjoint action in `t₂`, `κ · ∂ = -∂_{t₂} κ`):
`bₙ(t₁)(t₁ - t₂)^{-n-1} · ∂ = -(n + 1) bₙ(t₁)(t₁ - t₂)^{-n-2}`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, §7.13.19, unnumbered (equation (374)).
Catalogue: rt-con-geometric-construction-central-extension-differential-operat. -/
noncomputable def diagonalKernelDerivRight (b : ℕ →₀ Matrix ι ι (LaurentSeries k)) :
    ℕ →₀ Matrix ι ι (LaurentSeries k) :=
  b.sum fun n B ↦ Finsupp.single (n + 1) (-((n : k) + 1) • B)

end LaurentSeries

namespace LieAlgebra

/-- The data on which the Gelfand–Dikii bracket of a split semisimple Lie algebra `𝔤` depends:
Chevalley generators, which fix the Borel subalgebra `𝔟 = 𝔥 + 𝔫`, `𝔫 = ⟨e_i⟩`, and the
nondegenerate character `(p₋₁, ·)` of `𝔫`, `p₋₁ = Σ f_i`; and a nondegenerate invariant symmetric
form `( , )` on `𝔤`. The opers and the operator `∇` of each oper are determined by it.
See more: Beilinson–Drinfeld, Quantization of Hitchin, §3.7.14, unnumbered.
Catalogue: rt-con-gelfand-dickey-bracket. -/
structure GelfandDickeyDatum (k g ι : Type*) [Finite ι] [Field k] [LieRing g]
    [LieAlgebra k g] where
  /-- The Cartan subalgebra `𝔥`. -/
  cartan : LieSubalgebra k g
  /-- The Chevalley generators `e_i`, `h_i`, `f_i`. -/
  generators : Basis ι cartan
  /-- The form `( , )` on `𝔤`. -/
  form : LinearMap.BilinForm k g
  isSymm : form.IsSymm
  lieInvariant : form.lieInvariant g
  nondegenerate : form.Nondegenerate

end LieAlgebra

namespace ComplementaryLemmas.OperBracket

open LieAlgebra GelfandDickey

variable {k g ι : Type*} [Fintype ι] [DecidableEq ι] [Field k] [CharZero k] [LieRing g]
  [LieAlgebra k g] (D : GelfandDickeyDatum k g ι)

/-- The nilradical `𝔫 = ⟨e_i⟩` of the Borel subalgebra. -/
def nilradical : LieSubalgebra k g := LieSubalgebra.lieSpan k g (Set.range D.generators.e)

/-- The Borel subalgebra `𝔟 = 𝔥 + 𝔫`, as a subspace. -/
def borel : Submodule k g := D.cartan.toSubmodule ⊔ (nilradical D).toSubmodule

theorem orthogonal_nilradical : D.form.orthogonal (nilradical D).toSubmodule = borel D :=
  orthogonal_lieSpan D.generators D.lieInvariant D.isSymm D.nondegenerate

/-- The connections `d + η dt` on the trivial bundle on `Spec k((t))` with `η ∈ p₋₁ + 𝔟((t))`: the
level set of the moment map whose quotient by `N((t))` is `Op_𝔤(K)`. -/
def opers : Set (formalLoopAlgebra k g) :=
  operLevelSet k D.form (nilradical D) D.generators.principalNilpotent

/-- The operator `∇ = d/dt + ad η` of an oper on `𝔤((t))`, with the subspaces `𝔫((t))` and
`𝔟((t)) dt`, which give its tangent space (117) and its cotangent space (118). -/
noncomputable def operDatum (η : opers D) :
    AlgebraicGeometry.OperLieDatum k (formalLoopAlgebra k g) (formalLoopAlgebra k g) where
  n := loopSubmodule (nilradical D).toSubmodule
  bΩ := loopSubmodule (borel D)
  nabla := connection (η : formalLoopAlgebra k g)
  map_n_le := Submodule.map_le_iff_le_comap.mpr fun _ hu => orthogonal_nilradical D ▸
    connection_mem (fun _ hx _ hy => form_lieSpan_eq_zero D.generators D.lieInvariant hx hy)
      D.lieInvariant
      (fun _ hx _ hy => form_lie_principalNilpotent D.generators D.lieInvariant hx hy) η.2 hu
  nabla_lie := connection_lie _

end ComplementaryLemmas.OperBracket

namespace LieAlgebra

open ComplementaryLemmas.OperBracket ComplementaryLemmas.GelfandDickey

section GelfandDickey

variable {k g ι : Type*} [Fintype ι] [DecidableEq ι] [Field k] [CharZero k] [LieRing g]
  [LieAlgebra k g] (D : GelfandDickeyDatum k g ι)

/-- The residue pairing `Res : T_F × T*_F → k` of the tangent space `𝔟((t)) dt / ∇𝔫((t))` with the
cotangent space `{u | ∇u ∈ 𝔟((t)) dt} / 𝔫((t))` of the oper `F`.
See more: Beilinson–Drinfeld, Quantization of Hitchin, §3.7.15, unnumbered,
equation (119).
Catalogue: rt-con-gelfand-dickey-bracket. -/
noncomputable def GelfandDickeyDatum.res (η : opers D) :
    (operDatum D η).TangentSpace →ₗ[k] (operDatum D η).ConormalSpace →ₗ[k] k :=
  have h {x y} (hx : x ∈ (operDatum D η).n) (hy : y ∈ (operDatum D η).bΩ) :
      loopResidueForm k D.form x y = 0 :=
    loopResidueForm_eq_zero_of_orthogonal (fun x hx _ hy => (orthogonal_nilradical D).ge hy x hx)
      hx hy
  Submodule.liftQ _ (LinearMap.flip (Submodule.liftQ _ (LinearMap.flip
    ((loopResidueForm k D.form).domRestrict₁₂ _ _)) fun u hu => LinearMap.ext fun v =>
      (loopResidueForm_symm D.isSymm _ _).trans (h hu v.2))) fun v ⟨x, hx, hxv⟩ => LinearMap.ext fun u => by
        obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ u
        exact (congrArg (loopResidueForm k D.form · u) hxv.symm).trans
          ((res_connection D.lieInvariant _ x u).trans (neg_eq_zero.mpr (h hx u.2)))

/-- The operator `∇ : T*_F → T_F` of the oper `F`.
See more: Beilinson–Drinfeld, Quantization of Hitchin, §3.7.15, unnumbered,
equation (119).
Catalogue: rt-con-gelfand-dickey-bracket. -/
noncomputable def GelfandDickeyDatum.nabla (η : opers D) :
    (operDatum D η).ConormalSpace →ₗ[k] (operDatum D η).TangentSpace :=
  (operDatum D η).conormalToTangent

end GelfandDickey

end LieAlgebra

namespace ComplementaryLemmas.OperBracket

variable {k g ι : Type*} [Fintype ι] [DecidableEq ι] [Field k] [CharZero k] [LieRing g]
  [LieAlgebra k g] (D : LieAlgebra.GelfandDickeyDatum k g ι)

/-- `u ∈ T*_F` is the differential at the oper `F` of a function `φ` on the opers: for each
`v ∈ 𝔟((t))` the function `s ↦ φ(F + s v)` is a polynomial with linear coefficient `Res(v, u)`. -/
def IsDifferential (φ : opers D → k) (η : opers D) (u : (operDatum D η).ConormalSpace) : Prop :=
  ∀ v : (operDatum D η).bΩ, ∃ p : Polynomial k,
    (∀ (s : k) (h : (η : LieAlgebra.formalLoopAlgebra k g) + s • v ∈ opers D),
      φ ⟨_, h⟩ = p.eval s) ∧ p.coeff 1 = D.res η (Submodule.Quotient.mk v) u

variable {D}

theorem IsDifferential.add {φ ψ : opers D → k} {η : opers D}
    {u w : (operDatum D η).ConormalSpace} (hu : IsDifferential D φ η u)
    (hw : IsDifferential D ψ η w) : IsDifferential D (φ + ψ) η (u + w) := fun v => by
  obtain ⟨p, hp, hp1⟩ := hu v
  obtain ⟨q, hq, hq1⟩ := hw v
  exact ⟨p + q, fun s h => by rw [Polynomial.eval_add, ← hp s h, ← hq s h, Pi.add_apply],
    by rw [Polynomial.coeff_add, hp1, hq1, map_add]⟩

/-- `d(φψ) = φ dψ + ψ dφ`. -/
theorem IsDifferential.mul {φ ψ : opers D → k} {η : opers D}
    {u w : (operDatum D η).ConormalSpace} (hu : IsDifferential D φ η u)
    (hw : IsDifferential D ψ η w) : IsDifferential D (φ * ψ) η (φ η • w + ψ η • u) := fun v => by
  obtain ⟨p, hp, hp1⟩ := hu v
  obtain ⟨q, hq, hq1⟩ := hw v
  refine ⟨p * q, fun s h => by rw [Polynomial.eval_mul, ← hp s h, ← hq s h, Pi.mul_apply], ?_⟩
  have h0 : (η : LieAlgebra.formalLoopAlgebra k g) + (0 : k) • v = η := by
    rw [zero_smul, add_zero]
  have hη : (⟨_, h0.symm ▸ η.2⟩ : opers D) = η := Subtype.ext h0
  have hp0 := hp 0 (h0.symm ▸ η.2)
  have hq0 := hq 0 (h0.symm ▸ η.2)
  rw [hη, ← Polynomial.coeff_zero_eq_eval_zero] at hp0 hq0
  rw [Polynomial.mul_coeff_one, hp1, hq1, ← hp0, ← hq0, map_add, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, mul_comm (ψ η)]

variable (D)

/-- The coordinate ring `A_𝔤(K)` of `Op_𝔤(K)`, `K = k((t))`: the functions `φ` on the opers which
on the opers with a pole of order at most `N` are a polynomial in finitely many of the functions
`η ↦ Res(u, η)`, for each `N`, and which have at each oper `F` a differential in `T*_F`, i.e. do
not change to first order along the gauge group `N((t))`. -/
def functions : Subalgebra k (opers D → k) where
  carrier := {φ | (∀ N : ℕ, ∃ P : SymmetricAlgebra k (LieAlgebra.formalLoopAlgebra k g),
    ∀ η : opers D, (η : LieAlgebra.formalLoopAlgebra k g) ∈ GelfandDickey.loopPower (-N : ℤ) →
      φ η = LieAlgebra.connectionEval k D.form P η) ∧ ∀ η, ∃ u, IsDifferential D φ η u}
  mul_mem' hφ hψ := ⟨fun N => by
      obtain ⟨P, hP⟩ := hφ.1 N
      obtain ⟨Q, hQ⟩ := hψ.1 N
      exact ⟨P * Q, fun η hη => by rw [map_mul, Pi.mul_apply, Pi.mul_apply, hP η hη, hQ η hη]⟩,
    fun η => ⟨_, (hφ.2 η).choose_spec.mul (hψ.2 η).choose_spec⟩⟩
  add_mem' hφ hψ := ⟨fun N => by
      obtain ⟨P, hP⟩ := hφ.1 N
      obtain ⟨Q, hQ⟩ := hψ.1 N
      exact ⟨P + Q, fun η hη => by rw [map_add, Pi.add_apply, Pi.add_apply, hP η hη, hQ η hη]⟩,
    fun η => ⟨_, (hφ.2 η).choose_spec.add (hψ.2 η).choose_spec⟩⟩
  algebraMap_mem' c := ⟨fun N => ⟨algebraMap k _ c, fun η _ => by rw [AlgHom.commutes]; rfl⟩,
    fun η => ⟨0, fun v => ⟨Polynomial.C c, fun s h => by rw [Polynomial.eval_C]; rfl,
      by rw [map_zero, Polynomial.coeff_C_succ]⟩⟩⟩

/-- The differential `d_F φ ∈ T*_F` of `φ ∈ A_𝔤(K)` at the oper `F`. -/
noncomputable def differential (φ : functions D) (η : opers D) : (operDatum D η).ConormalSpace :=
  (φ.2.2 η).choose

end ComplementaryLemmas.OperBracket

namespace LieAlgebra

open ComplementaryLemmas.OperBracket in
/-- The Gelfand–Dikii bracket `{φ, ψ}(F) = Res(∇(d_F φ), d_F ψ)` of `φ, ψ ∈ A_𝔤(K)`.
See more: Beilinson–Drinfeld, Quantization of Hitchin, §3.7.15, unnumbered,
equation (119).
Catalogue: rt-con-gelfand-dickey-bracket. -/
noncomputable def GelfandDickeyDatum.bracket {k g ι : Type*} [Fintype ι] [DecidableEq ι] [Field k]
    [CharZero k] [LieRing g] [LieAlgebra k g] (D : GelfandDickeyDatum k g ι)
    (φ ψ : functions D) (η : opers D) : k :=
  D.res η (D.nabla η (differential D φ η)) (differential D ψ η)

/-- A Harish-Chandra module with Aut O-symmetry: a `(𝔤, K)`-module for the pair
`(Der O ⋉ 𝔤̃ ⊗ K, Aut⁰_Z O ⋉ G(O))` on which the centre `1 ∈ 𝔤̃` acts by the identity; here for
any Harish-Chandra pair `P` with a central element `1`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§5.4.9, unnumbered.
Catalogue: rt-con-harish-chandra-complexes-aut-o-symmetry. -/
structure HarishChandraPair.TwistedGKModule {k g K : Type*} [Field k] [LieRing g] [LieAlgebra k g]
    [Group K] (P : HarishChandraPair k g K) (one : LieAlgebra.center k g) (V : Type*)
    [AddCommGroup V] [Module k V] [LieRingModule g V] [LieModule k g V]
    extends P.GKModule V where
  /-- The centre acts in the standard way: `1 · v = v`. -/
  one_lie : ∀ v : V, ⁅(one : g), v⁆ = v

end LieAlgebra

namespace LieHom

variable {k L A B : Type*} [Field k] [LieRing L] [LieAlgebra k L] [Ring A] [Algebra k A] [Ring B]
  [Algebra k B]

/-- `Lie_𝔟 = a ⊗ 1 + 1 ⊗ l : 𝔟 → A ⊗ B` for Lie algebra maps `a`, `l` into associative algebras.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.13.13, equation (370).
Catalogue: rt-con-canonical-morphism-twisted-enveloping-algebra-h-h-0a. -/
def tensorSum (a : L →ₗ⁅k⁆ A) (l : L →ₗ⁅k⁆ B) : L →ₗ⁅k⁆ A ⊗[k] B where
  toFun x := a x ⊗ₜ 1 + 1 ⊗ₜ l x
  map_add' x y := by simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add]; abel
  map_smul' c x := by
    simp only [map_smul, RingHom.id_apply, smul_add, TensorProduct.smul_tmul',
      TensorProduct.tmul_smul]
  map_lie' {x y} := by
    simp only [LieHom.map_lie, Ring.lie_def, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, mul_one, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
    abel

end LieHom

namespace NormalizedEnvelopingAlgebra

variable (k : Type u) [Field k] {L : Type v} [LieRing L] [LieAlgebra k L]
  (one : LieAlgebra.center k L)

/-- `Z ⊂ U′`: the `ad 𝔤̃`-invariant elements of the twisted enveloping algebra `U′ = U(𝔤̃)/(1 - 1)`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.8.3, unnumbered.
Catalogue: rt-con-twisted-enveloping-algebra-u-g-centre-z-z-category-structure. -/
def invariants : Subalgebra k (NormalizedEnvelopingAlgebra k one) :=
  Subalgebra.centralizer k (Set.range fun x : L ↦ mk k one (UniversalEnvelopingAlgebra.ι k x))

/-- The action of `Z` on a `U′`-module (a twisted Harish-Chandra module): the `Z`-category
structure.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.8.3, unnumbered.
Catalogue: rt-con-twisted-enveloping-algebra-u-g-centre-z-z-category-structure. -/
def invariantsAction (M : Type*) [AddCommGroup M] [Module k M]
    [Module (NormalizedEnvelopingAlgebra k one) M]
    [IsScalarTower k (NormalizedEnvelopingAlgebra k one) M] :
    invariants k one →ₐ[k] Module.End k M :=
  (Algebra.lsmul k k M).comp (invariants k one).val

/-- The canonical morphism `h : U♭𝔥 → H⁰A` induced by a Lie map `Lie_𝔥 : 𝔥♭ → H⁰A` with
`Lie_𝔥(1) = 1`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.13.13, equation (370).
Catalogue: rt-con-canonical-morphism-twisted-enveloping-algebra-h-h-0a. -/
noncomputable def lift {A : Type*} [Ring A] [Algebra k A] (f : L →ₗ⁅k⁆ A) (hf : f one = 1) :
    NormalizedEnvelopingAlgebra k one →ₐ[k] A :=
  RingQuot.liftAlgHom k ⟨UniversalEnvelopingAlgebra.lift k f, fun x y h ↦ by
    obtain ⟨rfl, rfl⟩ := h; rw [UniversalEnvelopingAlgebra.lift_ι_apply, hf, map_one]⟩

end NormalizedEnvelopingAlgebra

namespace LieModule

variable (k g M : Type*) [Field k] [LieRing g] [LieAlgebra k g] [AddCommGroup M] [Module k M]
  [LieRingModule g M] [LieModule k g M]

/-- The dual action map `a* : M → 𝔤′* ⊗ M = Hom(𝔤′, M)`, `v ↦ (y ↦ y · v)`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §22.2, p. 137, unnumbered.
Catalogue: rt-con-explicit-twisted-harish-chandra-action-g-g-mod. -/
def dualAction : M →ₗ[k] g →ₗ[k] M :=
  ((toEnd k g M : g →ₗ⁅k⁆ Module.End k M) : g →ₗ[k] Module.End k M).flip

/-- The twisted action on `M ⊕ ε(𝔤′* ⊗ M)`:
`x(v₁ + εv₂) = a(x ⊗ v₁) + ε((a ⊗ id)(ad*(x) ⊗ v₁) + a(x ⊗ v₂))`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §22.2, p. 137, unnumbered.
Catalogue: rt-con-explicit-twisted-harish-chandra-action-g-g-mod. -/
def firstOrderTwistedAction (x : g) : Module.End k (M × (g →ₗ[k] M)) where
  toFun p := (⁅x, p.1⁆, dualAction k g M p.1 ∘ₗ (LieAlgebra.ad k g x : g →ₗ[k] g) +
    (toEnd k g M x : Module.End k M) ∘ₗ p.2)
  map_add' p q := Prod.ext (lie_add _ _ _) <| by
    simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_comp, LinearMap.comp_add]; abel
  map_smul' c p := Prod.ext (lie_smul _ _ _) <| by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_comp, LinearMap.comp_smul,
      RingHom.id_apply, smul_add]

/-- The isomorphism `M^(1) ≅ p*(M)|_{G′(1)} = M ⊕ ε(𝔤′* ⊗ M)`, `v₁ + εv₂ ↦ v₁ + ε(a*(v₁) + v₂)`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §22.2, p. 137, unnumbered.
Catalogue: rt-con-explicit-twisted-harish-chandra-action-g-g-mod. -/
def firstOrderTrivialization : (M × (g →ₗ[k] M)) ≃ₗ[k] M × (g →ₗ[k] M) where
  toFun p := (p.1, dualAction k g M p.1 + p.2)
  invFun p := (p.1, p.2 - dualAction k g M p.1)
  map_add' p q := Prod.ext rfl <| by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
  map_smul' c p := Prod.ext rfl <| by simp only [Prod.smul_fst, Prod.smul_snd, map_smul,
    RingHom.id_apply, smul_add]
  left_inv p := Prod.ext rfl (add_sub_cancel_left _ _)
  right_inv p := Prod.ext rfl (add_sub_cancel _ _)

end LieModule
