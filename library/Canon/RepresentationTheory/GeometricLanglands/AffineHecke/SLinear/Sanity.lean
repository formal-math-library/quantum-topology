import Canon.Lemmas.AlgebraicGroup.GeneralLinear
import Canon.Lemmas.ComplementaryLemmas.AffineHecke.SpecialLinearFunctions
import Canon.Lemmas.ComplementaryLemmas.AffineHecke.SpecialLinearTangent
import Canon.Lemmas.Comodule.Tannaka.Corestriction
import Canon.Lemmas.Comodule.TensorExact
import Canon.Lemmas.Hopf.BialgHomAntipode
import Canon.Lemmas.Hopf.BorelTwo
import Canon.Lemmas.Hopf.GeneralLinearTwoBorel
import Canon.Lemmas.Hopf.UnipotentPoints
import Canon.RepresentationTheory.GeometricLanglands.AffineHecke.SLinear
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.Bialgebra.TensorProduct

noncomputable section
open CategoryTheory

namespace LieModule.SLinearSanity

/-- A set lies in its Zariski closure. -/
theorem subset_zariskiClosure {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (S : Set V) :
    S ⊆ Module.zariskiClosure K S := by
  intro v hv
  simp only [Module.zariskiClosure, Set.mem_preimage, MvPolynomial.mem_zeroLocus_iff,
    MvPolynomial.mem_vanishingIdeal_iff]
  exact fun p hp => hp _ ⟨v, hv, rfl⟩

/-- A subset of `ℚ` containing every nonzero number is Zariski dense. -/
theorem zariskiClosure_eq_univ (S : Set ℚ) (hS : {w | w ≠ 0} ⊆ S) :
    Module.zariskiClosure ℚ S = Set.univ := by
  ext v
  simp only [Module.zariskiClosure, Set.mem_preimage, MvPolynomial.mem_zeroLocus_iff,
    MvPolynomial.mem_vanishingIdeal_iff, Set.mem_univ, iff_true]
  intro P hP
  set Q : Polynomial ℚ :=
    MvPolynomial.aeval (fun f : Module.Dual ℚ ℚ => Polynomial.C (f 1) * Polynomial.X) P
  have hQ : ∀ w : ℚ, Q.eval w = MvPolynomial.aeval (fun f : Module.Dual ℚ ℚ => f w) P := by
    intro w
    rw [← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply]
    refine congrArg (fun g => MvPolynomial.aeval g P) (funext fun f => ?_)
    simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_self,
      RingHom.id_apply]
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have hzero : Q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_ (Set.finite_singleton (0 : ℚ)).infinite_compl
    intro w hw
    show Q.IsRoot w
    rw [Polynomial.IsRoot.def, hQ]
    exact hP _ ⟨w, hS hw, rfl⟩
  rw [← hQ, hzero, Polynomial.eval_zero]

end LieModule.SLinearSanity

namespace ComplementaryLemmas.BasicAffine

open scoped TensorProduct
open AlgebraicGeometry AlgebraicGeometry.AffineGroupScheme
  AlgebraicGeometry.AffineGroupScheme.LieBracket

universe u

section General

variable {K : Type u} [Field K] {G : CommAlgCat.{u} K ⥤ GrpCat.{u}} {V : Type u} [AddCommGroup V]
  [Module K V] (ρ : AffineGroupScheme.Representation G V)

theorem act_one : act ρ 1 = 1 := by
  rw [act, map_one]
  exact LinearEquiv.conj_id _

theorem act_mul (g h : G.obj (.of K K)) : act ρ (g * h) = act ρ g * act ρ h := by
  rw [act, map_mul]
  exact LinearEquiv.conj_comp _ _ _

theorem act_inv_apply (g : G.obj (.of K K)) (v : V) : act ρ g⁻¹ (act ρ g v) = v := by
  rw [← Module.End.mul_apply, ← act_mul, inv_mul_cancel, act_one, Module.End.one_apply]

theorem act_apply_inv (g : G.obj (.of K K)) (v : V) : act ρ g (act ρ g⁻¹ v) = v := by
  simpa using act_inv_apply ρ g⁻¹ v

theorem act_ne_zero (g : G.obj (.of K K)) {v : V} (hv : v ≠ 0) : act ρ g v ≠ 0 := fun h =>
  hv (by rw [← act_inv_apply ρ g v, h, map_zero])

/-- A point of `G` over `K` acts on `V` over every `K`-algebra by the same endomorphism. -/
theorem app_map_ofId (R : Type u) [CommRing R] [Algebra K R] (g : G.obj (.of K K)) :
    Units.val (α := Module.End R (R ⊗[K] V))
      ((ρ.app (.of K R)).hom ((G.map (CommAlgCat.ofHom (Algebra.ofId K R))).hom g)) =
        (act ρ g).baseChange R := by
  have h := congrArg (fun t => t.hom g) (ρ.naturality (CommAlgCat.ofHom (Algebra.ofId K R)))
  simp only [GrpCat.comp_apply] at h
  refine (congrArg (Units.val (α := Module.End R (R ⊗[K] V))) h).trans ?_
  refine TensorProduct.AlgebraTensorModule.ext fun r v => ?_
  change r • (Algebra.ofId K R).toLinearMap.rTensor V (((ρ.app (.of K K)).hom g).1 (1 ⊗ₜ v)) = _
  have hv : ((ρ.app (.of K K)).hom g).1 (1 ⊗ₜ v) = 1 ⊗ₜ act ρ g v :=
    ((TensorProduct.lid K V).symm_apply_apply _).symm
  rw [hv, LinearMap.rTensor_tmul, TensorProduct.smul_tmul', LinearMap.baseChange_tmul]
  simp

/-- The adjoint action conjugates the endomorphism by which a tangent vector acts. -/
theorem lieAlgebraToEnd_adjoint (g : G.obj (.of K K)) (x : lieAlgebra G) :
    ρ.lieAlgebraToEnd (adjoint G g x) = act ρ g * ρ.lieAlgebraToEnd x * act ρ g⁻¹ := by
  have h : (ρ.app (.of K (DualNumber K))).hom (adjoint G g x).1 =
      (ρ.app (.of K (DualNumber K))).hom (pointAt G (DualNumber K) g) *
        (ρ.app (.of K (DualNumber K))).hom x.1 *
          (ρ.app (.of K (DualNumber K))).hom (pointAt G (DualNumber K) g⁻¹) := by
    rw [adjoint_val, map_mul, map_mul]
    congr 2
    exact (map_inv _ g).symm
  rw [lieAlgebraToEnd_eq, h]
  change tangentEnd (Units.val (α := Module.End (DualNumber K) (TensorProduct K (DualNumber K) V))
    ((ρ.app (.of K (DualNumber K))).hom (pointAt G (DualNumber K) g)) *
      Units.val (α := Module.End (DualNumber K) (TensorProduct K (DualNumber K) V))
        ((ρ.app (.of K (DualNumber K))).hom x.1) *
        Units.val (α := Module.End (DualNumber K) (TensorProduct K (DualNumber K) V))
          ((ρ.app (.of K (DualNumber K))).hom (pointAt G (DualNumber K) g⁻¹))) = _
  rw [app_map_ofId ρ (DualNumber K) g, app_map_ofId ρ (DualNumber K) g⁻¹,
    val_eq_one_add _ (app_mem_ker ρ x), ← lieAlgebraToEnd_eq]
  ext v
  simp [tangentEnd, sndPart, LinearMap.baseChange_tmul, TensorProduct.smul_tmul']

variable [(G ⋙ forget GrpCat).IsCorepresentable]

/-- A point of `G` is the image of the universal point. -/
theorem map_coreprx (R : CommAlgCat.{u} K) (g : G.obj R) :
    (G.map ((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm g)).hom
      (show G.obj (G ⋙ forget GrpCat).coreprX from (G ⋙ forget GrpCat).coreprx) = g := by
  have h := (G ⋙ forget GrpCat).corepresentableBy.homEquiv.apply_symm_apply g
  rw [(G ⋙ forget GrpCat).corepresentableBy.homEquiv_eq] at h
  exact h

/-- If all points of a reduced group `G` over the algebraically closed field `K` act trivially on a
representation, then so do its points over every `K`-algebra. -/
theorem app_eq_one [IsAlgClosed K] [FiniteDimensional K V]
    [Algebra.FiniteType K (G ⋙ forget GrpCat).coreprX]
    [IsReduced (G ⋙ forget GrpCat).coreprX] (h : ∀ g, act ρ g = 1) (R : CommAlgCat.{u} K)
    (g : G.obj R) : (ρ.app R).hom g = 1 := by
  let A := (G ⋙ forget GrpCat).coreprX
  let u : G.obj A := (G ⋙ forget GrpCat).coreprx
  have hu : (ρ.app A).hom u = 1 := by
    refine Units.ext (TensorProduct.AlgebraTensorModule.ext fun a v => ?_)
    let U : Module.End A (A ⊗[K] V) := Units.val ((ρ.app A).hom u)
    change U (a ⊗ₜ v) = a ⊗ₜ v
    suffices hv : U (1 ⊗ₜ v) = 1 ⊗ₜ v by
      rw [show a ⊗ₜ[K] v = a • (1 : A) ⊗ₜ[K] v by simp [TensorProduct.smul_tmul'], map_smul, hv]
    refine ((Module.finBasis K V).baseChange A).ext_elem fun j => sub_eq_zero.1 ?_
    rw [← Finsupp.sub_apply, ← map_sub]
    refine (HopfPoint.isNilpotent_of_forall_algHom_eq_zero (k := K) K fun φ => ?_).eq_zero
    have hφ (w : A ⊗[K] V) : φ (((Module.finBasis K V).baseChange A).repr w j) =
        (Module.finBasis K V).repr (TensorProduct.lid K V (φ.toLinearMap.rTensor V w)) j := by
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul a v => simp [mul_comm]
      | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
    have hn := congrArg (fun t => t.hom u) (ρ.naturality (CommAlgCat.ofHom φ))
    simp only [GrpCat.comp_apply] at hn
    have hU : TensorProduct.lid K V (φ.toLinearMap.rTensor V (U (1 ⊗ₜ v))) = v := by
      refine Eq.trans ?_ (LinearMap.congr_fun (h ((G.map (CommAlgCat.ofHom φ)).hom u)) v)
      refine congrArg (TensorProduct.lid K V) (Eq.symm ?_)
      refine (congrArg (fun M => Units.val (α := Module.End K (K ⊗[K] V)) M (1 ⊗ₜ v)) hn).trans ?_
      exact one_smul K _
    rw [hφ, map_sub, map_sub, hU, LinearMap.rTensor_tmul]
    simp
  have hn := congrArg (fun t => t.hom u)
    (ρ.naturality ((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm g))
  simp only [GrpCat.comp_apply] at hn
  rw [map_coreprx] at hn
  refine hn.trans ((congrArg _ hu).trans (map_one _))

/-- The Lie algebra of `G` acts on a representation. -/
theorem lieAlgebraToEnd_bracket [FiniteDimensional K V] (x y : lieAlgebra G) :
    ρ.lieAlgebraToEnd (bracket G x y) = ⁅ρ.lieAlgebraToEnd x, ρ.lieAlgebraToEnd y⁆ := by
  have h := congrArg (ρ.app (.of K (DualNumber₂ K))).hom (isCommutatorBracket_bracket G x y)
  simp only [map_mul, map_inv, app_push] at h
  exact (congrArg (fun z : lieAlgebra (Module.generalLinearGroupFunctor K V) =>
    tangentEnd (Units.val (α := Module.End (DualNumber K) (DualNumber K ⊗[K] V)) z.1))
    (push_eps₁₂_injective _ (h.symm.trans (isCommutatorBracket_gl _ _)))).trans (tangentEnd_glMk _)

/-- A common eigenvector of a Lie algebra `𝔟` of tangent vectors has a weight, which is a linear
form on `𝔟/[𝔟, 𝔟]`. -/
theorem exists_weight [FiniteDimensional K V] {hG : IsLinear G}
    (𝔟 : LieSubalgebra K (lieAlgCat G hG)) {v : V} (hv : v ≠ 0)
    (h : ∀ x ∈ 𝔟, ∃ c : K, ρ.lieAlgebraToEnd (ofVec x) v = c • v) :
    ∃ l : Module.Dual K (𝔟 ⧸ LieAlgebra.derivedSeries K 𝔟 1),
      ∀ x : 𝔟, ρ.lieAlgebraToEnd (ofVec x.1) v = l (Submodule.Quotient.mk x) • v := by
  obtain ⟨f, hf⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff K v).1 hv)
  let χ : 𝔟 →ₗ[K] K :=
    { toFun x := (f v)⁻¹ * f (ρ.lieAlgebraToEnd (ofVec x.1) v)
      map_add' x y := by
        rw [← mul_add, ← map_add, ← LinearMap.add_apply, ← lieAlgebraToEnd_mul]
        rfl
      map_smul' c x := by
        have hc := lieAlgebraToEnd_smul ρ c (ofVec x.1)
        rw [RingHom.id_apply, smul_eq_mul, mul_left_comm, ← smul_eq_mul c, ← map_smul,
          ← LinearMap.smul_apply, ← hc]
        rfl }
  have hχ (x : 𝔟) : ρ.lieAlgebraToEnd (ofVec x.1) v = χ x • v := by
    obtain ⟨c, hc⟩ := h x.1 x.2
    change _ = ((f v)⁻¹ * f (ρ.lieAlgebraToEnd (ofVec x.1) v)) • v
    rw [hc, map_smul, smul_eq_mul, mul_left_comm, inv_mul_cancel₀ hf, mul_one]
  have hker : (LieAlgebra.derivedSeries K 𝔟 1).toSubmodule ≤ LinearMap.ker χ := by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lieIdeal_oper_eq_linear_span',
      Submodule.span_le]
    rintro _ ⟨x, -, y, -, rfl⟩
    have hxy : ρ.lieAlgebraToEnd (ofVec (⁅x, y⁆ : 𝔟).1) v = 0 := by
      refine (LinearMap.congr_fun (lieAlgebraToEnd_bracket ρ (ofVec x.1) (ofVec y.1)) v).trans ?_
      rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, hχ, hχ,
        map_smul, map_smul, hχ, hχ, smul_comm, sub_self]
    change (f v)⁻¹ * f (ρ.lieAlgebraToEnd (ofVec (⁅x, y⁆ : 𝔟).1) v) = 0
    rw [hxy, map_zero, mul_zero]
  exact ⟨Submodule.liftQ _ χ hker, hχ⟩

end General

section Orbit

open LieModule LieModule.SLinearSanity

variable {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {G : CommAlgCat.{u} K ⥤ GrpCat.{u}}
  [(G ⋙ forget GrpCat).IsCorepresentable] {hG : IsLinear G} {ι : Type*} [Finite ι]
  {V : ι → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, FiniteDimensional K (V i)]
  (D : HighestWeightOrbitDatum hG V)

/-- An element of the Borel subalgebra at the point `g v₀` acts on `g v₀` by its image in `ť`. -/
theorem lieAlgebraToEnd_act_v₀ (g : G.obj (.of K K)) (x : D.borel g) (i : ι) :
    (D.ρ i).lieAlgebraToEnd (ofVec x.1) (act (D.ρ i) g (D.v₀ i)) =
      D.weight i (Submodule.Quotient.mk ⟨_, x.2⟩) • act (D.ρ i) g (D.v₀ i) := by
  have h := congrArg (act (D.ρ i) g) (D.lie_v₀ ⟨_, x.2⟩ i)
  rw [map_smul] at h
  refine Eq.trans ?_ h
  change _ = act (D.ρ i) g ((D.ρ i).lieAlgebraToEnd (adjoint G g⁻¹ (ofVec x.1)) (D.v₀ i))
  rw [lieAlgebraToEnd_adjoint, inv_inv]
  exact (act_apply_inv (D.ρ i) g _).symm

/-- The element `x` lies in the Borel subalgebra at the point `g v₀` of the orbit if and only if
`g v₀` is an eigenvector of `x` in every summand. -/
theorem mem_borel_iff (g : G.obj (.of K K)) (x : lieAlgCat G hG) :
    x ∈ D.borel g ↔ ∀ i, ∃ c : K, (D.ρ i).lieAlgebraToEnd (ofVec x) (act (D.ρ i) g (D.v₀ i)) =
      c • act (D.ρ i) g (D.v₀ i) := by
  refine ⟨fun hx i => ⟨_, lieAlgebraToEnd_act_v₀ D g ⟨x, hx⟩ i⟩, fun hx => ?_⟩
  refine D.mem_of_forall_exists _ fun i => ?_
  obtain ⟨c, hc⟩ := hx i
  refine ⟨c, ?_⟩
  change (D.ρ i).lieAlgebraToEnd (adjoint G g⁻¹ (ofVec x)) (D.v₀ i) = _
  rw [lieAlgebraToEnd_adjoint, inv_inv, Module.End.mul_apply, Module.End.mul_apply, hc, map_smul,
    act_inv_apply]

/-- The fibre of `C_ĝ̃` over the base point `v₀` is the Borel subalgebra `𝔟₀`. -/
theorem mk_v₀_mem_iff (x : lieAlgCat G hG) :
    (x, D.v₀) ∈ D.grothendieckBasicAffine ↔ x ∈ D.b₀ := by
  have h1 : x ∈ D.b₀ ↔ ∀ i, ∃ c : K, (D.ρ i).lieAlgebraToEnd (ofVec x) (D.v₀ i) = c • D.v₀ i :=
    ⟨fun hx i => ⟨_, D.lie_v₀ ⟨x, hx⟩ i⟩, D.mem_of_forall_exists x⟩
  constructor
  · rintro ⟨g, hg, -, hx⟩
    have hx := (mem_borel_iff D g x).1 hx
    rw [h1]
    intro i
    have hi : act (D.ρ i) g (D.v₀ i) = D.v₀ i := congrFun hg i
    simpa only [hi] using hx i
  · intro hx
    have hg (i : ι) : act (D.ρ i) 1 (D.v₀ i) = D.v₀ i := by rw [act_one, Module.End.one_apply]
    refine ⟨1, funext hg, ⟨1, rfl⟩, (mem_borel_iff D 1 x).2 fun i => ?_⟩
    rw [hg]
    exact h1.1 hx i

/-- `C_ĝ̃` is the part of `C̄_ĝ̃` over the orbit of `v₀`. -/
theorem mem_grothendieckBasicAffine_iff (x : lieAlgCat G hG) (v : ∀ i, V i) :
    (x, v) ∈ D.grothendieckBasicAffine ↔
      v ∈ D.basicAffineSpace ∧ ∃ t, (x, t, v) ∈ D.grothendieckBasicAffineClosure := by
  constructor
  · rintro ⟨g, rfl, -, hx⟩
    exact ⟨⟨g, rfl⟩, _, subset_zariskiClosure _ ⟨g, rfl⟩, lieAlgebraToEnd_act_v₀ D g ⟨x, hx⟩⟩
  · rintro ⟨⟨g, rfl⟩, t, -, ht⟩
    exact ⟨g, rfl, ⟨g, rfl⟩, (mem_borel_iff D g x).2 fun i => ⟨_, ht i⟩⟩

/-- If `Ǧ/Ǔ` is a point, then `Ǧ` is trivial. -/
theorem eq_one_of_subsingleton (h : D.basicAffineSpace.Subsingleton) (R : CommAlgCat.{u} K)
    (g : G.obj R) : g = 1 := by
  have : Algebra.FiniteType K (G ⋙ forget GrpCat).coreprX := D.isReductive.1
  have : Algebra.IsGeometricallyReduced K (G ⋙ forget GrpCat).coreprX := D.isReductive.2.1
  have : IsReduced (G ⋙ forget GrpCat).coreprX :=
    Algebra.isReduced_of_isGeometricallyReduced (k := K)
  refine D.isFaithful R g fun i => app_eq_one (D.ρ i) (fun g => LinearMap.ext fun w => ?_) R g
  let W : Submodule K (V i) := ⨅ g, LinearMap.eqLocus (act (D.ρ i) g) 1
  have hW {w : V i} : w ∈ W ↔ ∀ g, act (D.ρ i) g w = w := Submodule.mem_iInf _
  have hv : D.v₀ i ∈ W := hW.2 fun g => by
    have hg := congrFun (h ⟨g, rfl⟩ ⟨1, rfl⟩) i
    exact hg.trans (LinearMap.congr_fun (act_one (D.ρ i)) (D.v₀ i))
  have htop := (D.isIrreducible i W fun g w hw => by rwa [hW.1 hw g]).resolve_left fun h0 =>
    D.v₀_ne_zero i ((Submodule.mem_bot K).1 (h0 ▸ hv))
  exact hW.1 (htop ▸ Submodule.mem_top) g

end Orbit

end ComplementaryLemmas.BasicAffine

namespace Projectivization.SLinearSanity

open LieModule.SLinearSanity

universe u

/-- Degenerate: the cone over `X = ∅` is empty (no vertex; `S' = ∅`).
Catalogue: rt-con-serre-type-construction-s-linear-structure-via-linearized-pr. -/
theorem affineCone_empty {K W : Type u} [Field K] [AddCommGroup W] [Module K W] :
    affineCone K (∅ : Set (Projectivization K W)) = ∅ := by
  ext w
  simp only [affineCone, Module.zariskiClosure, Set.mem_preimage, MvPolynomial.mem_zeroLocus_iff,
    MvPolynomial.mem_vanishingIdeal_iff, Set.mem_empty_iff_false, iff_false]
  intro hw
  have h := hw 1 (by simp [puncturedCone])
  simp at h

/-- Degenerate: `R = O(C)` is the zero ring over `X = ∅` (`C = ∅`).
Catalogue: rt-con-serre-type-construction-s-linear-structure-via-linearized-pr. -/
theorem homogeneousCoordinateRing_empty {K W : Type u} [Field K] [AddCommGroup W] [Module K W] :
    Subsingleton (homogeneousCoordinateRing K (∅ : Set (Projectivization K W))) := by
  unfold Projectivization.homogeneousCoordinateRing
  rw [affineCone_empty, Set.image_empty, MvPolynomial.vanishingIdeal_empty]
  exact Ideal.Quotient.subsingleton_iff.2 rfl

/-- `R = O(C)` is not the zero ring for nonempty `X`: `1` does not vanish at a point `w ≠ 0` of
the cone over `[w] ∈ X`.
Catalogue: rt-con-serre-type-construction-s-linear-structure-via-linearized-pr. -/
theorem homogeneousCoordinateRing_nontrivial {K W : Type u} [Field K] [AddCommGroup W]
    [Module K W] {X : Set (Projectivization K W)} (hX : X.Nonempty) :
    Nontrivial (homogeneousCoordinateRing K X) := by
  unfold Projectivization.homogeneousCoordinateRing
  rw [Ideal.Quotient.nontrivial_iff, Ne, Ideal.eq_top_iff_one,
    MvPolynomial.mem_vanishingIdeal_iff]
  obtain ⟨x, hx⟩ := hX
  intro h
  have hw : x.rep ∈ affineCone K X :=
    subset_zariskiClosure _ ⟨x.rep_nonzero, by rw [Projectivization.mk_rep]; exact hx⟩
  simpa using h _ ⟨x.rep, hw, rfl⟩

/-- The cone over the point `ℙ(ℚ)` is `ℚ`. -/
theorem affineCone_univ : affineCone ℚ (Set.univ : Set (Projectivization ℚ ℚ)) = Set.univ :=
  zariskiClosure_eq_univ _ fun _ hw => ⟨hw, Set.mem_univ _⟩

/-- The vertex `0` lies in the boundary of the cone over the point `ℙ(ℚ)`.
Catalogue: rt-con-serre-type-construction-s-linear-structure-via-linearized-pr. -/
theorem zero_mem_coneBoundary :
    (0 : ℚ) ∈ coneBoundary ℚ (Set.univ : Set (Projectivization ℚ ℚ)) :=
  ⟨affineCone_univ ▸ Set.mem_univ _, fun ⟨h, _⟩ => h rfl⟩

/-- Non-instance: `1` (over the point of `X = ℙ(ℚ)`) is not in the boundary.
Catalogue: rt-con-serre-type-construction-s-linear-structure-via-linearized-pr. -/
theorem one_not_mem_coneBoundary :
    (1 : ℚ) ∉ coneBoundary ℚ (Set.univ : Set (Projectivization ℚ ℚ)) :=
  fun h => h.2 ⟨one_ne_zero, Set.mem_univ _⟩

end Projectivization.SLinearSanity

namespace CategoryTheory.SLinearSanity

/-- `{0}` is Zariski closed in a vector space. -/
theorem zariskiClosure_singleton_zero' {K V : Type*} [Field K] [AddCommGroup V] [Module K V] :
    Module.zariskiClosure K ({0} : Set V) = {0} := by
  ext w
  simp only [Module.zariskiClosure, Set.mem_preimage, MvPolynomial.mem_zeroLocus_iff,
    MvPolynomial.mem_vanishingIdeal_iff, Set.mem_singleton_iff]
  constructor
  · intro hw
    refine (Module.forall_dual_apply_eq_zero_iff K w).1 fun f => ?_
    simpa using hw (MvPolynomial.X f) (by rintro _ ⟨_, rfl, rfl⟩; simp)
  · rintro rfl p hp
    exact hp _ ⟨0, rfl, rfl⟩

/-- Over an infinite field, a set containing every nonzero vector of a nonzero space is
Zariski dense. -/
theorem zariskiClosure_eq_univ_of_ne_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Infinite K] (S : Set V) (hS : {w | w ≠ 0} ⊆ S) (u : V) (hu : u ≠ 0) :
    Module.zariskiClosure K S = Set.univ := by
  ext v
  simp only [Module.zariskiClosure, Set.mem_preimage, MvPolynomial.mem_zeroLocus_iff,
    MvPolynomial.mem_vanishingIdeal_iff, Set.mem_univ, iff_true]
  intro P hP
  by_cases hv : v = 0
  swap
  · exact hP _ ⟨v, hS hv, rfl⟩
  subst hv
  set Q : Polynomial K :=
    MvPolynomial.aeval (fun f : Module.Dual K V => Polynomial.C (f u) * Polynomial.X) P
  have hQ : ∀ s : K, Q.eval s = MvPolynomial.aeval (fun f : Module.Dual K V => f (s • u)) P := by
    intro s
    rw [← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply]
    refine congrArg (fun g => MvPolynomial.aeval g P) (funext fun f => ?_)
    simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_self,
      RingHom.id_apply, map_smul, smul_eq_mul, mul_comm]
  have hzero : Q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_ (Set.finite_singleton (0 : K)).infinite_compl
    intro s hs
    show Q.IsRoot s
    rw [Polynomial.IsRoot.def, hQ]
    exact hP _ ⟨s • u, hS (smul_ne_zero hs hu), rfl⟩
  have h0 := hQ 0
  rw [hzero, Polynomial.eval_zero, zero_smul] at h0
  exact h0.symm

end CategoryTheory.SLinearSanity

namespace ComplementaryLemmas.SerreBoundary

open Limits MonoidalCategory MonoidalLeftAction

set_option maxSynthPendingDepth 3

universe u

/-- Let an object `L` act by an exact functor, with a natural map `f X : L ⊙ X → X` such that
`f (L ⊙ X)` is `L ⊙ f X`. If only the zero object is killed by `f`, then `f` is invertible. -/
theorem isIso_of_isZero {C A : Type*} [Category* C] [MonoidalCategory C] [Category* A] [Abelian A]
    [MonoidalLeftAction C A] (L : C) [PreservesFiniteColimits (actionLeft A L)]
    (f : ∀ X : A, L ⊙ₗ X ⟶ X)
    (hf : ∀ {X Y : A} (g : X ⟶ Y), (L ⊴ₗ g) ≫ f Y = f X ≫ g) (hL : ∀ X, f (L ⊙ₗ X) = L ⊴ₗ f X)
    (h0 : ∀ X, f X = 0 → IsZero X) (X : A) : IsIso (f X) := by
  have hzero (Y Z : A) : (L ⊴ₗ (0 : Y ⟶ Z)) = 0 := (actionLeft A L).map_zero Y Z
  have : Mono (f X) := by
    refine Preadditive.mono_of_isZero_kernel _ (h0 _ ?_)
    rw [← cancel_mono (kernel.ι (f X)), ← hf, hL, ← actionHomRight_comp, kernel.condition, hzero,
      zero_comp]
  have : Epi (f X) := by
    refine Preadditive.epi_of_isZero_cokernel _ (h0 _ ?_)
    have : Epi (L ⊴ₗ cokernel.π (f X)) := inferInstanceAs (Epi ((actionLeft A L).map _))
    rw [← cancel_epi (L ⊴ₗ cokernel.π (f X)), hf, cokernel.condition, comp_zero]
  exact isIso_of_mono_of_epi _

/-- The same for the restriction along `φ : L → D` of a natural map `m X : D ⊙ X → X` of module
functors, where the two factors of `L ⊗ L` may be exchanged. -/
theorem isIso_comp_of_isZero {C A : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    [Category* A] [Abelian A] [MonoidalLeftAction C A] {L D : C}
    [PreservesFiniteColimits (actionLeft A L)] (hL : (β_ L L).hom = 𝟙 _) (φ : L ⟶ D)
    (m : ∀ X : A, D ⊙ₗ X ⟶ X) (hm : ∀ {X Y : A} (g : X ⟶ Y), (D ⊴ₗ g) ≫ m Y = m X ≫ g)
    (hmL : ∀ X, m (L ⊙ₗ X) = (αₗ D L X).inv ≫ ((β_ D L).hom ⊵ₗ X) ≫ (αₗ L D X).hom ≫ (L ⊴ₗ m X))
    (h0 : ∀ X, (φ ⊵ₗ X) ≫ m X = 0 → IsZero X) (X : A) : IsIso ((φ ⊵ₗ X) ≫ m X) := by
  have hβ : φ ▷ L ≫ (β_ D L).hom = L ◁ φ := by
    rw [BraidedCategory.braiding_naturality_left, hL, Category.id_comp]
  refine isIso_of_isZero L (fun X => (φ ⊵ₗ X) ≫ m X) (fun g => ?_) (fun X => ?_) h0 X
  · rw [← Category.assoc, action_exchange, Category.assoc, hm, Category.assoc]
  · rw [hmL, actionHomLeft_action]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← comp_actionHomLeft_assoc, hβ, whiskerLeft_actionHomLeft, actionHomRight_comp]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- A map `D ⊙ X → Y`, restricted along `φ : L → D ≅ D ⊗ 𝟙`. -/
theorem comp_rightUnitor_inv_actionHomLeft {C A : Type*} [Category* C] [MonoidalCategory C]
    [Category* A] [MonoidalLeftAction C A] {L D : C} (φ : L ⟶ D) {X Y : A} (m : D ⊙ₗ X ⟶ Y) :
    ((φ ≫ (ρ_ D).inv) ⊵ₗ X) ≫ (αₗ D (𝟙_ C) X).hom ≫ (D ⊴ₗ (λₗ X).hom) ≫ m = (φ ⊵ₗ X) ≫ m := by
  rw [← Category.assoc (αₗ D (𝟙_ C) X).hom, ← rightUnitor_actionHom, ← comp_actionHomLeft_assoc,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- A natural map `m X : D ⊙ X → X` of module functors is commutative. -/
theorem braiding_comp {C A : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    [Category* A] [MonoidalLeftAction C A] {D : C} (m : ∀ X : A, D ⊙ₗ X ⟶ X)
    (hm : ∀ {X Y : A} (g : X ⟶ Y), (D ⊴ₗ g) ≫ m Y = m X ≫ g)
    (hD : ∀ X, m (D ⊙ₗ X) = (αₗ D D X).inv ≫ ((β_ D D).hom ⊵ₗ X) ≫ (αₗ D D X).hom ≫ (D ⊴ₗ m X))
    (X : A) : ((β_ D D).hom ⊵ₗ X) ≫ (αₗ D D X).hom ≫ (D ⊴ₗ m X) ≫ m X =
      (αₗ D D X).hom ≫ (D ⊴ₗ m X) ≫ m X := by
  conv_rhs => rw [hm, hD]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

open scoped TensorProduct
open Projectivization ComplementaryLemmas.SerreAction

/-- The two factors of `L ⊗ L` may be exchanged if `L` is a line. -/
theorem braiding_self {K D : Type u} [Field K] [CommRing D] [HopfAlgebra K D] (L : FDComod K D)
    (hL : Module.finrank K L = 1) : (β_ L L).hom = 𝟙 (L ⊗ L) := by
  obtain ⟨l, -, hl⟩ := finrank_eq_one_iff'.1 hL
  refine FDComod.hom_ext (TensorProduct.ext' fun x y => ?_)
  obtain ⟨a, rfl⟩ := hl x
  obtain ⟨b, rfl⟩ := hl y
  change (b • l) ⊗ₜ[K] (a • l) = (a • l) ⊗ₜ[K] (b • l)
  rw [TensorProduct.smul_tmul_smul, TensorProduct.smul_tmul_smul, mul_comm]

variable {K B : Type u} [Field K] [IsAlgClosed K] [CharZero K] [CommRing B] [HopfAlgebra K B]
  [Algebra.FiniteType K B] {W : FDComod K B} {E : LinearizedEmbedding W} {A : Type*} [Category* A]
  [Abelian A] [Linear K A] (S : SerreLinearStructure E A)

/-- The actions of two linear forms commute. -/
theorem braiding_mul_mul (X : A) : letI := S.action
    ((β_ (degreeOneDual W) (degreeOneDual W)).hom ⊵ₗ X) ≫ (αₗ _ _ X).hom ≫
        (degreeOneDual W ⊴ₗ S.mul.app X) ≫ S.mul.app X =
      (αₗ _ _ X).hom ≫ (degreeOneDual W ⊴ₗ S.mul.app X) ≫ S.mul.app X := by
  let := S.action
  exact braiding_comp (fun X => S.mul.app X) (fun g => S.mul.naturality g)
    (S.mul_compatible (degreeOneDual W)) X

include S in
/-- Over the empty `X` there is only the zero object: the constant function `1` vanishes on the
empty cone and acts by the identity. -/
theorem isZero_of_X_eq_empty (hX : E.X = ∅) (X : A) : IsZero X := by
  let := S.action
  have h := S.mul_relations 0 (dualTensorPow W 0) (𝟙 _) (fun v w hw => by
    rw [hX, Projectivization.SLinearSanity.affineCone_empty] at hw
    exact hw.elim) X
  rw [id_actionHomLeft, Category.id_comp] at h
  change (λₗ[ProductRep K B] X).hom = 0 at h
  rw [IsZero.iff_id_eq_zero, ← (λₗ[ProductRep K B] X).inv_hom_id, h, comp_zero]

/-- An object on which all linear forms act by zero is zero: it would lie over the vertex of the
cone, which is not a point of `S`. -/
theorem isZero_of_mul_eq_zero (X : A) (h : letI := S.action; S.mul.app X = 0) : IsZero X := by
  let := S.action
  refine S.isZero_of_boundary 1 (degreeOneDual W) (ρ_ (degreeOneDual W)).inv (fun w hw => ?_) X ?_
  · obtain ⟨f, hf⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff K w).1 hw.1)
    refine ⟨f, ?_⟩
    change f w * 1 ≠ 0
    rwa [mul_one]
  · rw [← Category.id_comp (ρ_ (degreeOneDual W)).inv]
    exact (comp_rightUnitor_inv_actionHomLeft _ (S.mul.app X)).trans
      ((congrArg (_ ≫ ·) h).trans comp_zero)

/-- Let `φ` be a linear form on `W` without zeros on the cone of `X`, on which `H × G_m` acts by a
character `L`. Then `φ` is invertible on `A`: the complex `L ⊗ O → O` lives on the boundary of `S`
and acts by zero. -/
theorem isIso_mul {L : ProductRep K B} (hL : Module.finrank K L = 1) (φ : L ⟶ degreeOneDual W)
    (hφ : ∀ w ∈ puncturedCone K E.X, ∃ l : L,
      Module.Dual.eval K W w (FDComod.Hom.toLinearMap φ l) ≠ 0) (X : A) :
    letI := S.action; IsIso ((φ ⊵ₗ X) ≫ S.mul.app X) := by
  let := S.action
  have := S.preservesFiniteColimits L
  refine isIso_comp_of_isZero (braiding_self L hL) φ (fun X => S.mul.app X)
    (fun g => S.mul.naturality g) (S.mul_compatible L) (fun X h => ?_) X
  refine S.isZero_of_boundary 1 L (φ ≫ (ρ_ (degreeOneDual W)).inv) (fun w hw => ?_) X ?_
  · obtain ⟨l, hl⟩ := hφ w hw
    refine ⟨l, ?_⟩
    change Module.Dual.eval K W w (FDComod.Hom.toLinearMap φ l) * 1 ≠ 0
    rwa [mul_one]
  · exact (comp_rightUnitor_inv_actionHomLeft φ (S.mul.app X)).trans h

end ComplementaryLemmas.SerreBoundary

namespace ComplementaryLemmas.SerreAction

open Limits MonoidalCategory MonoidalLeftAction Projectivization
open scoped TensorProduct

set_option maxSynthPendingDepth 3

universe u

section Group

variable {K B : Type u} [Field K] [CommRing B] [HopfAlgebra K B] (W : FDComod K B)

/-- A point of the group acts on the contragredient representation by `f ↦ f ∘ h⁻¹`. -/
theorem eval_act_dual (h : B →ₐ[K] K) (f : Module.Dual K W) (w : W) :
    Module.Dual.eval K W (FDComod.act h.toLinearMap W w) (FDComod.act h.toLinearMap W.dual f) =
      f w := by
  let b := Module.finBasis K W
  have hb (i : Fin _) : FDComod.act h.toLinearMap W (b i) =
      ∑ l, h (FDComod.coeff W b l i) • b l := by
    rw [FDComod.act_apply, FDComod.coact_basis]
    simp
  have hd (j : Fin _) : FDComod.act h.toLinearMap W.dual (b.coord j) =
      ∑ l, h (HopfAlgebra.antipode K (FDComod.coeff W b j l)) • b.coord l := by
    refine (congrArg (fun t => TensorProduct.rid K _ (h.toLinearMap.lTensor _ t))
      (FDComod.dualCoact_coord W b j)).trans ?_
    simp
  refine LinearMap.congr_fun₂ (f := (Module.Dual.eval K W ∘ₗ FDComod.act h.toLinearMap W).flip ∘ₗ
    FDComod.act h.toLinearMap W.dual) (g := LinearMap.id) ?_ f w
  refine b.dualBasis.ext fun j => b.ext fun i => ?_
  rw [Module.Basis.coe_dualBasis]
  change Module.Dual.eval K W (FDComod.act h.toLinearMap W (b i))
    (FDComod.act h.toLinearMap W.dual (b.coord j)) = b.coord j (b i)
  have hc := congrArg h ((FDComod.isComatrix_coeff W b).sum_antipode_mul j i)
  rw [hd, hb]
  simp only [map_sum, map_mul] at hc
  simp [Finsupp.single_apply, hc, eq_comm]

/-- A point of the group acts injectively. -/
theorem act_ne_zero (h : B →ₐ[K] K) {w : W} (hw : w ≠ 0) :
    FDComod.act h.toLinearMap W w ≠ 0 := fun h0 =>
  hw ((Module.forall_dual_apply_eq_zero_iff K w).1 fun f => by
    have h1 := eval_act_dual W h f w
    rw [h0, map_zero] at h1
    exact h1.symm)

/-- The point `(h, c)` of `H × G_m` acts on linear forms by `f ↦ c · (f ∘ h⁻¹)`. -/
theorem eval_act_degreeOneDual (p : B ⊗[K] LaurentPolynomial K →ₐ[K] K) (f : Module.Dual K W)
    (w : W) :
    Module.Dual.eval K W
        (FDComod.act (p.comp Algebra.TensorProduct.includeLeft).toLinearMap W w)
        (FDComod.act p.toLinearMap (degreeOneDual W) f) =
      p (1 ⊗ₜ LaurentPolynomial.T 1) * f w := by
  have h : p.toLinearMap ∘ₗ (weightOne K B).toLinearMap = p (1 ⊗ₜ LaurentPolynomial.T 1) •
      (p.comp Algebra.TensorProduct.includeLeft).toLinearMap := by
    refine LinearMap.ext fun b => ?_
    change p (b ⊗ₜ LaurentPolynomial.T 1) = p (1 ⊗ₜ LaurentPolynomial.T 1) * p (b ⊗ₜ 1)
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  have h1 : FDComod.act p.toLinearMap (degreeOneDual W) = p (1 ⊗ₜ LaurentPolynomial.T 1) •
      FDComod.act (p.comp Algebra.TensorProduct.includeLeft).toLinearMap W.dual := by
    refine (FDComod.act_corestrictObj (weightOne K B) p.toLinearMap W.dual).trans ?_
    rw [h, FDComod.act, LinearMap.lTensor_smul, LinearMap.smul_comp, LinearMap.comp_smul]
    rfl
  rw [h1, ← eval_act_dual W (p.comp Algebra.TensorProduct.includeLeft) f w]
  rfl

/-- The group acts on the cone `C`: a polynomial that vanishes on the cone of `X` still does after a
substitution by an element of the group. -/
theorem act_mem_affineCone [IsAlgClosed K] [CharZero K] [Algebra.FiniteType K B] {W : FDComod K B}
    (E : LinearizedEmbedding W) (h : B →ₐ[K] K) {w : W} (hw : w ∈ affineCone K E.X) :
    FDComod.act h.toLinearMap W w ∈ affineCone K E.X := by
  simp only [affineCone, Module.zariskiClosure, Set.mem_preimage,
    MvPolynomial.mem_zeroLocus_iff] at hw ⊢
  intro p hp
  rw [MvPolynomial.mem_vanishingIdeal_iff] at hp
  have hr : MvPolynomial.rename (fun f : Module.Dual K W => f ∘ₗ FDComod.act h.toLinearMap W) p ∈
      MvPolynomial.vanishingIdeal K
        ((fun v (f : Module.Dual K W) => f v) '' puncturedCone K E.X) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    rintro _ ⟨u, hu, rfl⟩
    rw [MvPolynomial.aeval_rename]
    exact hp _ ⟨_, E.stable h u hu, rfl⟩
  have h1 := hw _ hr
  rwa [MvPolynomial.aeval_rename] at h1

end Group

section Action

variable {K D C : Type u} [Field K] [CommRing D] [HopfAlgebra K D] [CommRing C] [HopfAlgebra K C]
  (φ : D →ₐc[K] C)

/-- The representations of a group act on those of a second group by restriction along a
homomorphism from the second group to the first. -/
@[instance_reducible]
def restrictAction : MonoidalLeftAction (FDComod K D) (FDComod K C) :=
  letI := endofunctorMonoidalCategory (FDComod K C)
  actionOfMonoidalFunctorToEndofunctorMop
    (FDComod.corestrict φ.toCoalgHom ⋙ curriedActionMop (FDComod K C) (FDComod K C))

theorem preservesFiniteLimits_actionLeft (V : FDComod K D) :
    letI := restrictAction φ; PreservesFiniteLimits (actionLeft (FDComod K C) V) :=
  inferInstanceAs (PreservesFiniteLimits (tensorLeft ((FDComod.corestrict φ.toCoalgHom).obj V)))

theorem preservesFiniteColimits_actionLeft (V : FDComod K D) :
    letI := restrictAction φ; PreservesFiniteColimits (actionLeft (FDComod K C) V) :=
  inferInstanceAs (PreservesFiniteColimits (tensorLeft ((FDComod.corestrict φ.toCoalgHom).obj V)))

end Action

section Orbit

variable {K B C : Type u} [Field K] [CommRing B] [HopfAlgebra K B] [CommRing C] [HopfAlgebra K C]
  {W : FDComod K B} {w : W} (π : B →ₐc[K] C) (χ : LaurentPolynomial K →ₐc[K] C)

/-- A group that maps to `H` by `π` and to `G_m` by `χ` maps to `H × G_m`. -/
abbrev pairHom : B ⊗[K] LaurentPolynomial K →ₐc[K] C :=
  (Bialgebra.mulBialgHom K C).comp (Bialgebra.TensorProduct.map π χ)

/-- The value at `w` of the coaction on a linear form `f`. -/
theorem lid_eval_dualCoact (f : Module.Dual K W) :
    TensorProduct.lid K B ((Module.Dual.eval K W w).rTensor B (FDComod.dualCoact W f)) =
      HopfAlgebra.antipode K (TensorProduct.lid K B (f.rTensor B (W.coact w))) := by
  have h (t : Module.Dual K W ⊗[K] B) :
      TensorProduct.lid K B ((Module.Dual.eval K W w).rTensor B t) = dualTensorHom K W B t w := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, LinearMap.add_apply]
    | tmul g b => simp
  rw [h]
  exact LinearMap.congr_fun (LinearEquiv.apply_symm_apply (dualTensorHomEquiv K W B) _) w

variable (hT : π.toCoalgHom.toLinearMap.lTensor W (W.coact w) =
  w ⊗ₜ[K] χ (LaurentPolynomial.T 1))

/-- The value of the linear forms at a vector `w` that the group `T` fixes. -/
def valueHom : (FDComod.corestrict (pairHom π χ).toCoalgHom).obj (degreeOneDual W) ⟶
    𝟙_ (FDComod K C) :=
  FDComod.ofHom (M := (FDComod.corestrict (pairHom π χ).toCoalgHom).obj (degreeOneDual W))
    (N := 𝟙_ (FDComod K C)) (Module.Dual.eval K W w) <| by
    refine LinearMap.ext fun (f : Module.Dual K W) => (TensorProduct.lid K C).injective ?_
    have h1 (t : Module.Dual K W ⊗[K] B) :
        TensorProduct.lid K C ((Module.Dual.eval K W w).rTensor C
          ((pairHom π χ).toCoalgHom.toLinearMap.lTensor _
            ((weightOne K B).toLinearMap.lTensor _ t))) =
          π (TensorProduct.lid K B ((Module.Dual.eval K W w).rTensor B t)) *
            χ (LaurentPolynomial.T 1) := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy, add_mul]
      | tmul g b =>
        change g w • (π b * χ (LaurentPolynomial.T 1)) = π (g w • b) * χ (LaurentPolynomial.T 1)
        rw [map_smul, smul_mul_assoc]
    have h2 : π (TensorProduct.lid K B (f.rTensor B (W.coact w))) =
        f w • χ (LaurentPolynomial.T 1) := by
      have h3 (t : W ⊗[K] B) : π (TensorProduct.lid K B (f.rTensor B t)) =
          TensorProduct.lid K C (f.rTensor C (π.toCoalgHom.toLinearMap.lTensor W t)) := by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul v b => exact map_smul π (f v) b
      rw [h3, hT, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
    refine Eq.trans ?_ (h1 (FDComod.dualCoact W f)).symm
    rw [lid_eval_dualCoact, Hopf.bialgHom_antipode, h2, map_smul, ← Hopf.bialgHom_antipode,
      LaurentPolynomial.antipode_T, smul_mul_assoc, ← map_mul, ← LaurentPolynomial.T_add,
      neg_add_cancel, LaurentPolynomial.T_zero, map_one]
    rfl

/-- A linear form `f` acts on the representations of `T` by the number `f w`. -/
def valueMul : letI := restrictAction (pairHom π χ)
    actionLeft (FDComod K C) (degreeOneDual W) ⟶ 𝟭 _ where
  app X := (valueHom π χ hT ▷ X) ≫ (λ_ X).hom
  naturality X Y g := by
    change (_ ◁ g) ≫ (valueHom π χ hT ▷ Y) ≫ (λ_ Y).hom = ((valueHom π χ hT ▷ X) ≫ (λ_ X).hom) ≫ g
    rw [whisker_exchange_assoc, leftUnitor_naturality, Category.assoc]

theorem valueMul_apply (X : FDComod K C) (f : Module.Dual K W) (x : X) :
    FDComod.Hom.toLinearMap ((valueMul π χ hT).app X) (f ⊗ₜ[K] x) = f w • x := rfl

/-- A tensor `f₁ ⊗ ⋯ ⊗ f_d` acts by the number `f₁ w ⋯ f_d w`. -/
theorem dualTensorPowMul_valueMul (d : ℕ) (X : FDComod K C) (t : dualTensorPow W d) (x : X) :
    letI := restrictAction (pairHom π χ)
    FDComod.Hom.toLinearMap (dualTensorPowMul (valueMul π χ hT) d X) (t ⊗ₜ[K] x) =
      evalTensorPow W w d t • x := by
  let := restrictAction (pairHom π χ)
  induction d generalizing X with
  | zero => rfl
  | succ d ih =>
    refine LinearMap.congr_fun
      (f := FDComod.Hom.toLinearMap (dualTensorPowMul (valueMul π χ hT) (d + 1) X) ∘ₗ
        (TensorProduct.mk K (dualTensorPow W (d + 1)) X).flip x)
      (g := (evalTensorPow W w (d + 1)).smulRight x) ?_ t
    refine TensorProduct.ext' (R := K) (M := degreeOneDual W) (N := dualTensorPow W d)
      fun (f : Module.Dual K W) t => ?_
    change FDComod.Hom.toLinearMap ((valueMul π χ hT).app X) (f ⊗ₜ[K]
      FDComod.Hom.toLinearMap (dualTensorPowMul (valueMul π χ hT) d X) (t ⊗ₜ[K] x)) =
        (f w * evalTensorPow W w d t) • x
    rw [ih, valueMul_apply π χ hT, smul_smul]

variable [IsAlgClosed K] [CharZero K] [Algebra.FiniteType K B] (E : LinearizedEmbedding W)

/-- Let the group `T` fix a vector `w` over a point of `X`. Then the representations of `T` are
linear over `S`; if `T` is the whole stabilizer, they are the sheaves on the orbit of the point. -/
def orbitStructure (hw : w ∈ puncturedCone K E.X) : SerreLinearStructure E (FDComod K C) where
  action := restrictAction (pairHom π χ)
  preservesFiniteLimits := preservesFiniteLimits_actionLeft (pairHom π χ)
  preservesFiniteColimits := preservesFiniteColimits_actionLeft (pairHom π χ)
  actionHomLeft_add f g X := FDComod.hom_ext (LinearMap.rTensor_add X _ _)
  actionHomLeft_smul c _ _ f X := FDComod.hom_ext (LinearMap.rTensor_smul X c _)
  mul := valueMul π χ hT
  mul_compatible V X := by
    refine FDComod.hom_ext (TensorProduct.ext_threefold' fun (f : Module.Dual K W) v x => ?_)
    exact (valueMul_apply π χ hT ((FDComod.corestrict (pairHom π χ).toCoalgHom).obj V ⊗ X) f
      (v ⊗ₜ[K] x)).trans ((TensorProduct.tmul_smul (f w) v x).symm.trans
        (congrArg (v ⊗ₜ[K] ·) (valueMul_apply π χ hT X f x).symm))
  mul_relations d V ψ hψ X := by
    refine FDComod.hom_ext (TensorProduct.ext' fun v x => ?_)
    exact (dualTensorPowMul_valueMul π χ hT d X (FDComod.Hom.toLinearMap ψ v) x).trans
      ((congrArg (· • x) (hψ v w (LieModule.SLinearSanity.subset_zariskiClosure _ hw))).trans
        (zero_smul K x))
  isZero_of_boundary d V ψ hψ X h := by
    obtain ⟨v, hv⟩ := hψ w hw
    refine (IsZero.iff_id_eq_zero X).2 (FDComod.hom_ext (LinearMap.ext fun x => ?_))
    have h1 := LinearMap.congr_fun (congrArg FDComod.Hom.toLinearMap h) (v ⊗ₜ[K] x)
    have h2 := (dualTensorPowMul_valueMul π χ hT d X _ x).symm.trans h1
    exact (smul_eq_zero.1 h2).resolve_left hv

end Orbit

section ProjectiveLine

open HopfPoint

variable (K : Type u) [Field K]

/-- An upper triangular matrix as an element of `GL₂`. -/
def triangularMatrix : GLTwo K →ₐc[K] BorelTwo.CoordRing K :=
  BialgHom.ofAlgHom (GLTwo.lift ![![BorelTwo.y 0, BorelTwo.y 1], ![0, BorelTwo.y 2]]
      (by simpa using BorelTwo.isUnit_y_zero_mul_y_two (k := K)))
    (GLTwo.algHom_ext fun i j => by
      rw [AlgHom.comp_apply, GLTwo.lift_x, Bialgebra.counitAlgHom_apply,
        Bialgebra.counitAlgHom_apply, GLTwo.counit_x]
      fin_cases i <;> fin_cases j <;> simp [BorelTwo.counit_y])
    (GLTwo.algHom_ext fun i j => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
        Bialgebra.comulAlgHom_apply, GLTwo.comul_x, GLTwo.lift_x]
      fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, BorelTwo.comul_y])

theorem leftEntryAlgHom_T : (gmPoint K (isUnit_of_mul_isUnit_left
    (BorelTwo.isUnit_y_zero_mul_y_two (k := K))).unit).val.ofConv (LaurentPolynomial.T 1) =
      BorelTwo.y 0 :=
  (gmPoint_T K _ 1).trans (by simp)

/-- The upper left entry of an upper triangular matrix. -/
def leftEntry : LaurentPolynomial K →ₐc[K] BorelTwo.CoordRing K :=
  BialgHom.ofAlgHom (gmPoint K (isUnit_of_mul_isUnit_left
      (BorelTwo.isUnit_y_zero_mul_y_two (k := K))).unit).val.ofConv
    ((AddMonoidAlgebra.lift K _ ℤ).symm.injective (MonoidHom.ext_mint (by
      simp [AddMonoidAlgebra.lift_symm_apply, BorelTwo.counit_y, leftEntryAlgHom_T])))
    ((AddMonoidAlgebra.lift K _ ℤ).symm.injective (MonoidHom.ext_mint (by
      simp [AddMonoidAlgebra.lift_symm_apply, BorelTwo.comul_y, leftEntryAlgHom_T])))

/-- The group `GL₂` acting on the plane. -/
abbrev plane : FDComod K (GLTwo K) := FDComod.ofMatrix GLTwo.x ⟨GLTwo.comul_x, GLTwo.counit_x⟩

/-- An upper triangular matrix multiplies the first basis vector by its upper left entry. -/
theorem triangularMatrix_coact : (triangularMatrix K).toCoalgHom.toLinearMap.lTensor (plane K)
    ((plane K).coact (Pi.single 0 1)) =
      (Pi.single 0 1 : Fin 2 → K) ⊗ₜ[K] leftEntry K (LaurentPolynomial.T 1) := by
  have h (i : Fin 2) : triangularMatrix K (GLTwo.x i 0) = ![BorelTwo.y 0, 0] i := by
    refine (GLTwo.lift_x ![![BorelTwo.y 0, BorelTwo.y 1], ![0, BorelTwo.y 2]]
      (by simpa using BorelTwo.isUnit_y_zero_mul_y_two (k := K)) i 0).trans ?_
    fin_cases i <;> rfl
  have h1 : leftEntry K (LaurentPolynomial.T 1) = BorelTwo.y 0 := leftEntryAlgHom_T K
  rw [FDComod.ofMatrix_coact_single, h1, Fin.sum_univ_two, map_add]
  change Pi.single 0 1 ⊗ₜ[K] triangularMatrix K (GLTwo.x 0 0) +
    Pi.single 1 1 ⊗ₜ[K] triangularMatrix K (GLTwo.x 1 0) = _
  rw [h, h]
  simp

/-- The value of a function at the scalar matrix `-1`. -/
def negOne : BorelTwo.CoordRing K →ₐ[K] K := BorelTwo.lift ![-1, 0, -1] (by simp)

theorem negOne_y (i : Fin 3) : negOne K (BorelTwo.y i) = ![-1, 0, -1] i := BorelTwo.lift_y _ _ i

/-- The scalar matrix `-1` is central. -/
theorem negOne_central :
    (TensorProduct.rid K (BorelTwo.CoordRing K)).toLinearMap ∘ₗ
        (negOne K).toLinearMap.lTensor (BorelTwo.CoordRing K) ∘ₗ Coalgebra.comul =
      (TensorProduct.lid K (BorelTwo.CoordRing K)).toLinearMap ∘ₗ
        (negOne K).toLinearMap.rTensor (BorelTwo.CoordRing K) ∘ₗ Coalgebra.comul := by
  have h : ((Algebra.TensorProduct.rid K K (BorelTwo.CoordRing K)).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id K _) (negOne K))).comp (Bialgebra.comulAlgHom K _) =
        ((Algebra.TensorProduct.lid K (BorelTwo.CoordRing K)).toAlgHom.comp
          (Algebra.TensorProduct.map (negOne K) (AlgHom.id K _))).comp
            (Bialgebra.comulAlgHom K _) :=
    BorelTwo.algHom_ext fun i => by
      fin_cases i <;> simp [BorelTwo.comul_y, negOne_y]
  exact congrArg AlgHom.toLinearMap h

/-- The scalar matrix `-1`, which is central, acts on all representations. -/
def signTransformation : 𝟭 (FDComod K (BorelTwo.CoordRing K)) ⟶ 𝟭 _ where
  app X := FDComod.ofHom (M := X) (N := X) (FDComod.act (negOne K).toLinearMap X)
    ((FDComod.mem_homSubmodule _).1 (FDComod.act_mem_homSubmodule _ (negOne_central K) X))
  naturality _ _ g := FDComod.hom_ext (FDComod.act_comm _ g).symm

/-- The character `(h, c) ↦ c` of `GL₂ × G_m`. -/
abbrev character : ProductRep K (GLTwo K) :=
  FDComod.ofMatrix (d := 1) (fun _ _ => 1 ⊗ₜ LaurentPolynomial.T 1)
    ⟨fun _ _ => by
      rw [TensorProduct.comul_tmul, Bialgebra.comul_one, LaurentPolynomial.comul_T,
        Algebra.TensorProduct.one_def]
      simp, fun i j => by simp [Subsingleton.elim i j]⟩

theorem act_negOne_character :
    FDComod.act (negOne K).toLinearMap
      ((FDComod.corestrict (pairHom (triangularMatrix K) (leftEntry K)).toCoalgHom).obj
        (character K) ⊗ 𝟙_ _) ((Pi.single 0 1 : Fin 1 → K) ⊗ₜ[K] (1 : K)) =
      -((Pi.single 0 1 : Fin 1 → K) ⊗ₜ[K] (1 : K)) := by
  have h1 : ((FDComod.corestrict (pairHom (triangularMatrix K) (leftEntry K)).toCoalgHom).obj
      (character K)).coact (Pi.single 0 1 : Fin 1 → K) =
        (Pi.single 0 1 : Fin 1 → K) ⊗ₜ[K] BorelTwo.y 0 := by
    refine (congrArg ((pairHom (triangularMatrix K) (leftEntry K)).toCoalgHom.toLinearMap.lTensor _)
      (FDComod.ofMatrix_coact_single _ _ 0)).trans ?_
    rw [Fin.sum_univ_one, LinearMap.lTensor_tmul]
    refine congrArg (_ ⊗ₜ[K] ·) ?_
    change triangularMatrix K 1 * leftEntry K (LaurentPolynomial.T 1) = _
    rw [map_one, one_mul]
    exact leftEntryAlgHom_T K
  have h2 : negOne K (BorelTwo.y 0 * 1) = -1 := by rw [mul_one, negOne_y]; rfl
  rw [FDComod.act_apply]
  refine (congrArg (fun t => TensorProduct.rid K _ ((negOne K).toLinearMap.lTensor _
    (FDComod.mulTensor K _ _ _ (t ⊗ₜ[K] _)))) h1).trans ?_
  exact (congrArg (· • ((Pi.single 0 1 : Fin 1 → K) ⊗ₜ[K] (1 : K))) h2).trans (neg_one_smul K _)

variable [IsAlgClosed K] [CharZero K]

/-- The projective line with the action of `GL₂`. -/
def projectiveLine : LinearizedEmbedding (plane K) where
  X := Set.univ
  stable h _ hw := ⟨act_ne_zero _ h hw.1, Set.mem_univ _⟩
  isLocallyClosed := by
    have h : affineCone K (Set.univ : Set (Projectivization K (plane K))) = Set.univ :=
      CategoryTheory.SLinearSanity.zariskiClosure_eq_univ_of_ne_zero _
        (fun _ hw => ⟨hw, Set.mem_univ _⟩) (Pi.single 0 1) (by simp)
    refine ⟨{0}, CategoryTheory.SLinearSanity.zariskiClosure_singleton_zero', ?_⟩
    ext w
    simp [puncturedCone, h]

/-- The `GL₂`-equivariant sheaves on the projective line, that is, the representations of the group
of upper triangular matrices, are linear over the quotient of the projective line by `GL₂`. -/
def projectiveLineStructure :
    SerreLinearStructure (projectiveLine K) (FDComod K (BorelTwo.CoordRing K)) :=
  orbitStructure (triangularMatrix K) (leftEntry K) (triangularMatrix_coact K) (projectiveLine K)
    ⟨by simp, Set.mem_univ _⟩

/-- A point of the projective line is not stable under `GL₂`. -/
theorem X_ne_singleton (E : LinearizedEmbedding (plane K)) :
    E.X ≠ {Projectivization.mk K (Pi.single 0 1 : Fin 2 → K) (by simp)} := by
  intro hX
  let h : GLTwo K →ₐ[K] K := GLTwo.lift ![![0, 1], ![1, 0]] (by simp)
  have h1 : FDComod.act h.toLinearMap (plane K) (Pi.single 0 1) = Pi.single 1 1 := by
    have hx (i : Fin 2) : h (GLTwo.x i 0) = ![![0, 1], ![1, 0]] i 0 := GLTwo.lift_x _ _ i 0
    rw [FDComod.act_apply, FDComod.ofMatrix_coact_single]
    simp [hx]
  have h2 : (Pi.single 0 1 : Fin 2 → K) ∈ puncturedCone K E.X := ⟨by simp, by rw [hX]; rfl⟩
  obtain ⟨_, h3⟩ := E.stable h _ h2
  rw [hX, Set.mem_singleton_iff, Projectivization.mk_eq_mk_iff, h1] at h3
  obtain ⟨a, ha⟩ := h3
  simpa using congrFun ha 1

/-- Let a linear form act on the equivariant sheaves by its value at the first basis vector times
the central matrix `-1`. This is natural, but does not commute with the action of `Rep(GL₂ × G_m)`,
so it gives no linear structure. -/
theorem not_exists_serre_sign :
    ¬ ∃ S : SerreLinearStructure (projectiveLine K) (FDComod K (BorelTwo.CoordRing K)),
      ∃ _ : S.action = restrictAction (pairHom (triangularMatrix K) (leftEntry K)),
        HEq S.mul (valueMul (triangularMatrix K) (leftEntry K) (triangularMatrix_coact K) ≫
          signTransformation K) := by
  rintro ⟨S, hA, hm⟩
  obtain ⟨act, hl, hc, hadd, hsmul, mul, hcompat, hrel⟩ := S
  dsimp only at hA hm
  subst hA
  have h0 := hcompat (character K) (𝟙_ _)
  rw [eq_of_heq hm] at h0
  have h := LinearMap.congr_fun (congrArg FDComod.Hom.toLinearMap h0)
    ((LinearMap.proj 0 : Module.Dual K (Fin 2 → K)) ⊗ₜ[K]
      ((Pi.single 0 1 : Fin 1 → K) ⊗ₜ[K] (1 : K)))
  have h1 : FDComod.act (negOne K).toLinearMap (𝟙_ _) (1 : K) = (1 : K) :=
    (congrArg (· • (1 : K)) (map_one (negOne K))).trans (one_smul K 1)
  have h2 : (LinearMap.proj 0 : Module.Dual K (Fin 2 → K)) (Pi.single 0 1) = 1 := by simp
  have h3 : -((Pi.single 0 1 : Fin 1 → K) ⊗ₜ[K] (1 : K)) =
      (Pi.single 0 1 : Fin 1 → K) ⊗ₜ[K] (1 : K) := by
    refine (act_negOne_character K).symm.trans (Eq.trans ?_ (h.trans ?_))
    · exact congrArg (FDComod.act (negOne K).toLinearMap
        ((FDComod.corestrict (pairHom (triangularMatrix K) (leftEntry K)).toCoalgHom).obj
          (character K) ⊗ 𝟙_ _)) ((congrArg (· • _) h2).trans (one_smul K _)).symm
    · exact congrArg ((Pi.single 0 1 : Fin 1 → K) ⊗ₜ[K] ·)
        ((congrArg (FDComod.act (negOne K).toLinearMap (𝟙_ _))
          ((congrArg (· • (1 : K)) h2).trans (one_smul K 1))).trans h1)
  have h4 := congrFun (congrArg (TensorProduct.rid K (Fin 1 → K)) h3) 0
  exact absurd (by simpa using h4) (by norm_num : (-1 : K) ≠ 1)

end ProjectiveLine

end ComplementaryLemmas.SerreAction

namespace ComplementaryLemmas.BasicAffine

open AlgebraicGeometry.AffineGroupScheme AlgebraicGeometry.AffineGroupScheme.LieBracket

universe u

section Plane

open LieModule LieModule.SLinearSanity CategoryTheory.SLinearSanity SpecialLinearPlane

variable {K : Type u} [Field K]

theorem act_plane (g : (AlgebraicGroup.SL2.functor K).obj (.of K K)) (v : Fin 2 → K) :
    act (plane K) g v = g.1.mulVec v := lid_plane_apply g v

theorem act_plane_single (g : (AlgebraicGroup.SL2.functor K).obj (.of K K)) (i : Fin 2) :
    act (plane K) g (Pi.single 0 1) i = g.1 i 0 := by
  rw [act_plane, Matrix.mulVec_single_one]
  rfl

/-- Every nonzero vector of the plane is the first column of a matrix of determinant one. -/
theorem exists_act_plane_eq {v : Fin 2 → K} (hv : v ≠ 0) :
    ∃ g, act (plane K) g (Pi.single 0 1) = v := by
  have h (g : (AlgebraicGroup.SL2.functor K).obj (.of K K)) (h0 : g.1 0 0 = v 0)
      (h1 : g.1 1 0 = v 1) : act (plane K) g (Pi.single 0 1) = v := by
    ext i
    rw [act_plane_single]
    fin_cases i
    · exact h0
    · exact h1
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := fun h1 => hv (by ext i; fin_cases i <;> assumption)
    exact ⟨⟨!![v 0, -(v 1)⁻¹; v 1, 0], by simp [h1]⟩, h _ rfl rfl⟩
  · exact ⟨⟨!![v 0, 0; v 1, (v 0)⁻¹], by simp [h0]⟩, h _ rfl rfl⟩

/-- A tangent vector of `SL₂` belongs to the upper triangular matrices if and only if it preserves
the line of the first basis vector. -/
theorem mem_lieSubalgebra_borel_iff (x : lieAlgCat _ (isLinear_functor K)) :
    x ∈ lieSubalgebra (isLinear_functor K) (SpecialLinearBorel.borel K) ↔
      ∃ c : K, (plane K).lieAlgebraToEnd (ofVec x) (Pi.single 0 1) = c • Pi.single 0 1 := by
  refine mem_range_differentialLinear_borel.trans ?_
  rw [lieAlgebraToEnd_plane, Matrix.mulVec_single_one]
  constructor
  · intro h
    refine ⟨tangentMatrix (ofVec x) 0 0, ?_⟩
    ext i
    fin_cases i
    · simp
    · simpa using h
  · rintro ⟨c, hc⟩
    simpa using congrFun hc 1

theorem tangentMatrix_injective {x y : lieAlgebra (AlgebraicGroup.SL2.functor K)}
    (h : tangentMatrix x = tangentMatrix y) : x = y :=
  Subtype.ext (Subtype.ext (Matrix.ext fun i j => TrivSqZeroExt.ext
    ((fst_apply x i j).trans (fst_apply y i j).symm) (congrFun₂ h i j)))

/-- The diagonal matrix with the entries `a` and `-a` is a tangent vector of `SL₂`. -/
theorem exists_tangentMatrix_eq (a : K) :
    ∃ x : lieAlgebra (AlgebraicGroup.SL2.functor K), tangentMatrix x = !![a, 0; 0, -a] := by
  let X : Matrix (Fin 2) (Fin 2) (DualNumber K) :=
    !![1 + .inr a, 0; 0, 1 - .inr a]
  have hX : X.det = 1 := by
    rw [Matrix.det_fin_two_of]
    ext <;> simp
  refine ⟨⟨⟨X, hX⟩, MonoidHom.mem_ker.2 (Subtype.ext ?_)⟩, ?_⟩
  · change X.map TrivSqZeroExt.fst = 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X]
  · change X.map TrivSqZeroExt.snd = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X]

theorem tangentMatrix_trace (x : lieAlgebra (AlgebraicGroup.SL2.functor K)) :
    tangentMatrix x 1 1 = - tangentMatrix x 0 0 := by
  have h := congrArg TrivSqZeroExt.snd x.1.det_coe
  rw [Matrix.det_fin_two] at h
  simp [fst_apply] at h
  exact eq_neg_of_add_eq_zero_left h

variable [IsAlgClosed K] [CharZero K]

variable (K) in
/-- The plane with the action of `SL₂`, whose Borel subgroup of upper triangular matrices fixes the
line of the first basis vector. -/
def planeDatum : HighestWeightOrbitDatum (isLinear_functor K) fun _ : Unit => Fin 2 → K where
  isReductive := isReductive_functor K
  isConnected := AlgebraicGroup.SL2.isConnected_functor K
  ρ _ := plane K
  isIrreducible _ W hW := by
    refine or_iff_not_imp_left.2 fun h => (Submodule.eq_top_iff' (p := W)).2 fun v => ?_
    obtain ⟨w, hw, h0⟩ := W.ne_bot_iff.1 h
    rcases eq_or_ne v 0 with rfl | hv
    · exact W.zero_mem
    obtain ⟨a, rfl⟩ := exists_act_plane_eq h0
    obtain ⟨b, rfl⟩ := exists_act_plane_eq hv
    have h1 := hW a⁻¹ _ hw
    rw [act_inv_apply (plane K) a] at h1
    exact hW b _ h1
  isFaithful R g h := plane_app_injective K R ((h ()).trans (map_one _).symm)
  B₀ := SpecialLinearBorel.borel K
  isBorel := SpecialLinearBorel.isBorel_borel K
  v₀ _ := Pi.single 0 1
  v₀_ne_zero _ := by simp
  weight _ := (exists_weight (plane K) _ (by simp) fun x => (mem_lieSubalgebra_borel_iff x).1).choose
  lie_v₀ x _ :=
    (exists_weight (plane K) _ (by simp) fun x => (mem_lieSubalgebra_borel_iff x).1).choose_spec x
  mem_of_forall_exists x hx := (mem_lieSubalgebra_borel_iff x).2 (hx ())
  isNilpotent_sub_one g hg _ := by
    have h0 : g.1 0 0 = 1 := by simpa [act_plane_single] using congrFun (hg ()) 0
    have h1 : g.1 1 0 = 0 := by simpa [act_plane_single] using congrFun (hg ()) 1
    have h2 := g.det_coe
    rw [Matrix.det_fin_two, h0, h1, mul_zero, sub_zero, one_mul] at h2
    refine ⟨2, LinearMap.ext fun v => ?_⟩
    have h (v : Fin 2 → K) : (act (plane K) g - 1) v = Pi.single 0 (g.1 0 1 * v 1) := by
      rw [LinearMap.sub_apply, act_plane]
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0, h1, h2]
    rw [sq, Module.End.mul_apply, h, h]
    simp
  exists_eval_eq f hf := by
    obtain ⟨p, hp⟩ := exists_value_eq_firstColumn f fun g u h0 h1 => hf g u fun _ => by
      ext i
      rw [act_plane_single]
      fin_cases i
      · simpa using h0
      · simpa using h1
    refine ⟨p.rename fun i => LinearMap.proj i ∘ₗ LinearMap.proj (), fun g => (hp g).trans ?_⟩
    rw [MvPolynomial.aeval_rename, MvPolynomial.aeval_eq_eval]
    congr 2
    ext i
    exact (act_plane_single g i).symm

/-- For the plane the orbit of the highest weight vector consists of the nonzero vectors. -/
theorem basicAffineSpace_planeDatum : (planeDatum K).basicAffineSpace = {v | v ≠ 0} := by
  ext v
  constructor
  · rintro ⟨g, rfl⟩ h
    exact act_ne_zero (plane K) g ((planeDatum K).v₀_ne_zero ()) (congrFun h ())
  · intro hv
    have h0 : v () ≠ 0 := fun h => hv (funext fun _ => h)
    obtain ⟨g, hg⟩ := exists_act_plane_eq h0
    exact ⟨g, funext fun _ => hg⟩

/-- For the plane the affine closure of the orbit is everything. -/
theorem basicAffineClosure_planeDatum : (planeDatum K).basicAffineClosure = Set.univ :=
  zariskiClosure_eq_univ_of_ne_zero _ basicAffineSpace_planeDatum.ge (planeDatum K).v₀ fun h =>
    (planeDatum K).v₀_ne_zero () (congrFun h ())

/-- For the plane `C_ĝ̃` consists of the matrices of trace zero with an eigenvector. -/
theorem mem_grothendieckBasicAffine_planeDatum (x : lieAlgCat _ (isLinear_functor K))
    (v : Unit → Fin 2 → K) : (x, v) ∈ (planeDatum K).grothendieckBasicAffine ↔
      v ≠ 0 ∧ ∃ c : K, (tangentMatrix (ofVec x)).mulVec (v ()) = c • v () := by
  constructor
  · rintro ⟨g, hg, -, hx⟩
    have hv : act ((planeDatum K).ρ ()) g ((planeDatum K).v₀ ()) = v () := congrFun hg ()
    obtain ⟨c, hc⟩ := (mem_borel_iff (planeDatum K) g x).1 hx ()
    rw [hv] at hc
    exact ⟨basicAffineSpace_planeDatum.le ⟨g, hg⟩, c, (lieAlgebraToEnd_plane _ _).symm.trans hc⟩
  · rintro ⟨hv, c, hc⟩
    obtain ⟨g, rfl⟩ := basicAffineSpace_planeDatum.ge hv
    exact ⟨g, rfl, ⟨g, rfl⟩, (mem_borel_iff (planeDatum K) g x).2 fun _ =>
      ⟨c, (lieAlgebraToEnd_plane _ _).trans hc⟩⟩

/-- The group `SL₂` has a Cartan of dimension one, which the highest weight of the plane identifies
with the base field. -/
theorem weight_planeDatum_bijective : Function.Bijective ((planeDatum K).weight ()) := by
  have hw (x : (planeDatum K).b₀) : (planeDatum K).weight () (Submodule.Quotient.mk x) =
      tangentMatrix (ofVec x.1) 0 0 := by
    have h := congrFun ((planeDatum K).lie_v₀ x ()) 0
    change (plane K).lieAlgebraToEnd (ofVec x.1) (Pi.single 0 1) 0 =
      ((planeDatum K).weight () (Submodule.Quotient.mk x) • Pi.single 0 1 : Fin 2 → K) 0 at h
    rw [lieAlgebraToEnd_plane, Matrix.mulVec_single_one] at h
    simpa using h.symm
  have hb (x : lieAlgebra (AlgebraicGroup.SL2.functor K)) :
      toVec x ∈ (planeDatum K).b₀ ↔ tangentMatrix x 1 0 = 0 :=
    mem_range_differentialLinear_borel
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro t ht
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ t
    rw [hw] at ht
    obtain ⟨h, hh⟩ := exists_tangentMatrix_eq (2⁻¹ : K)
    have hm : toVec h ∈ (planeDatum K).b₀ := (hb h).2 (by simp [hh])
    have hx : x = ⁅(⟨_, hm⟩ : (planeDatum K).b₀), x⁆ := by
      refine Subtype.ext (tangentMatrix_injective (x := ofVec x.1) ?_)
      have hX : tangentMatrix (ofVec x.1) = !![0, tangentMatrix (ofVec x.1) 0 1; 0, 0] := by
        conv_lhs => rw [Matrix.eta_fin_two (tangentMatrix (ofVec x.1)), tangentMatrix_trace, ht,
          (hb (ofVec x.1)).1 x.2, neg_zero]
      refine Eq.trans ?_ (tangentMatrix_bracket h (ofVec x.1)).symm
      rw [hh, hX]
      simp
      ring
    rw [Submodule.Quotient.mk_eq_zero, hx]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
  · intro a
    obtain ⟨h, hh⟩ := exists_tangentMatrix_eq a
    refine ⟨Submodule.Quotient.mk ⟨toVec h, (hb h).2 (by simp [hh])⟩, (hw _).trans ?_⟩
    change tangentMatrix h 0 0 = a
    simp [hh]

/-- For the plane `C̄_ĝ̃` consists of the triples `(x, t, v)` where the matrix `x` multiplies the vector
`v` with the number `t`. -/
theorem mem_grothendieckBasicAffineClosure_planeDatum (x : lieAlgCat _ (isLinear_functor K))
    (t : (planeDatum K).Cartan) (v : Unit → Fin 2 → K) :
    (x, t, v) ∈ (planeDatum K).grothendieckBasicAffineClosure ↔
      (tangentMatrix (ofVec x)).mulVec (v ()) = (planeDatum K).weight () t • v () := by
  rw [← lieAlgebraToEnd_plane]
  exact ⟨fun h => h.2 (), fun h => ⟨basicAffineClosure_planeDatum.ge (Set.mem_univ v), fun _ => h⟩⟩

/-- For the plane the map from `C̄_ĝ̃` to pairs `(x, v)` is bijective over `C_ĝ̃`. -/
theorem existsUnique_cartan_planeDatum {x : lieAlgCat _ (isLinear_functor K)}
    {v : Unit → Fin 2 → K} (h : (x, v) ∈ (planeDatum K).grothendieckBasicAffine) :
    ∃! t, (x, t, v) ∈ (planeDatum K).grothendieckBasicAffineClosure := by
  obtain ⟨hv, c, hc⟩ := (mem_grothendieckBasicAffine_planeDatum x v).1 h
  obtain ⟨t, rfl⟩ := weight_planeDatum_bijective.2 c
  refine ⟨t, (mem_grothendieckBasicAffineClosure_planeDatum x t v).2 hc, fun s hs => ?_⟩
  have hs := (mem_grothendieckBasicAffineClosure_planeDatum x s v).1 hs
  have h0 : v () ≠ 0 := fun h0 => hv (funext fun _ => h0)
  exact weight_planeDatum_bijective.1 (smul_left_injective K h0 (hs.symm.trans hc))

end Plane

end ComplementaryLemmas.BasicAffine
