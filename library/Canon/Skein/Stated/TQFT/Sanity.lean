import Canon.Skein.Stated.TQFT

noncomputable section

open Set unitInterval CategoryTheory MonoidalCategory TensorProduct LaurentPolynomial
open scoped Manifold

/-- The empty open subset of the half-plane: an empty smooth surface on `𝓡∂ 2` (helper; the type
`Empty` carries no smooth structure by instance). -/
abbrev StatedEmptyHalfPlane : Type := ↥(⊥ : TopologicalSpace.Opens (EuclideanHalfSpace 2))

local instance isEmpty_statedEmptyHalfPlane : IsEmpty StatedEmptyHalfPlane :=
  ⟨fun x => TopologicalSpace.Opens.mem_bot.mp x.2⟩

/-- The model vector space of `StatedEmptyHalfPlane` has dimension `2`. -/
local instance fact_finrank_statedEuclideanPlane :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

section Surfaces

/-- The empty surface with no edges, on the empty open subset of the half-plane; its
thickening carries the (empty) orientation: there is no point to orient. -/
def statedEmptySurface : IndexedSurface (𝓡∂ 2) where
  F := StatedEmptyHalfPlane
  S :=
    { Edge := Empty
      edge := fun a => a.elim
      injective := fun p => p.1.elim
      edge_mem := fun a => a.elim
      finrank_eq := finrank_euclideanSpace_fin
      compactSpace := inferInstance
      t2Space := inferInstance }
  o :=
    ⟨fun x => (isEmpty_statedEmptyHalfPlane.false x.1).elim,
      fun x => (isEmpty_statedEmptyHalfPlane.false x.1).elim⟩
  isPositive := fun a => a.elim
  ib := ⟨0, 0, Equiv.equivEmpty _⟩

/-- Every indexed surface is homeomorphic to itself (the identity keeps the edge indices).
Catalogue: qt-def-cobordism-category-of-bordered-surfaces-source-category-of-a. -/
theorem IndexedSurface.isHomeomorphic_refl {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {𝓝 : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E]
    [Fact (Module.finrank ℝ E = 2)] (X : IndexedSurface 𝓝) : X.IsHomeomorphic X :=
  ⟨rfl, rfl, ArcMarkedSurface.Embedding.id X.S X.o, fun x => ⟨x, rfl⟩, by rintro (i | i) <;> rfl⟩

/-- The empty surface is not homeomorphic to a surface with nonempty carrier.
Catalogue: qt-def-cobordism-category-of-bordered-surfaces-source-category-of-a. -/
theorem not_isHomeomorphic_emptySurface (X : IndexedSurface (𝓡∂ 2)) [Nonempty X.F] :
    ¬ statedEmptySurface.IsHomeomorphic X := by
  rintro ⟨-, -, e, hs, -⟩
  obtain ⟨y⟩ := ‹Nonempty X.F›
  exact (isEmpty_statedEmptyHalfPlane.false (hs y).choose).elim

/-- In `X ⊔ Y` the left edge `i < n` is the `i`-th left edge of `X`.
Catalogue: qt-def-cobordism-category-of-bordered-surfaces-source-category-of-a. -/
theorem IndexedSurface.sum_edges_inl_castAdd {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {𝓝 : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E]
    [Fact (Module.finrank ℝ E = 2)] (X Y : IndexedSurface 𝓝)
    (i : Fin X.ib.nLeft) :
    (X.sum Y).ib.edges (.inl (Fin.castAdd Y.ib.nLeft i)) = .inl (X.ib.edges (.inl i)) := by
  show (X.ib.edges.sumCongr Y.ib.edges) (Equiv.sumSumSumComm _ _ _ _
    (.inl (finSumFinEquiv.symm (Fin.castAdd Y.ib.nLeft i)))) = _
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

/-- In `X ⊔ Y` the right edge `n + j` is the `j`-th right edge of `Y`.
Catalogue: qt-def-cobordism-category-of-bordered-surfaces-source-category-of-a. -/
theorem IndexedSurface.sum_edges_inr_natAdd {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {𝓝 : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E]
    [Fact (Module.finrank ℝ E = 2)] (X Y : IndexedSurface 𝓝)
    (j : Fin Y.ib.nRight) :
    (X.sum Y).ib.edges (.inr (Fin.natAdd X.ib.nRight j)) = .inr (Y.ib.edges (.inr j)) := by
  show (X.ib.edges.sumCongr Y.ib.edges) (Equiv.sumSumSumComm _ _ _ _
    (.inr (finSumFinEquiv.symm (Fin.natAdd X.ib.nRight j)))) = _
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

/-- `X ⊔ Y` is the composite of `X` and `Y` along no edges (when `X` has no right and `Y` no left
edges): the identity of `X.F ⊕ Y.F` glues nothing, and the edges keep their numbers.
Catalogue: qt-def-cobordism-category-of-bordered-surfaces-source-category-of-a. -/
theorem IndexedSurface.isComposite_sum {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {𝓝 : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E]
    [Fact (Module.finrank ℝ E = 2)] (X Y : IndexedSurface 𝓝)
    (h : X.ib.nRight = Y.ib.nLeft) (hL : (X.sum Y).ib.nLeft = X.ib.nLeft)
    (hR : (X.sum Y).ib.nRight = Y.ib.nRight) : X.IsComposite Y (X.sum Y) h hL hR := by
  have hX : X.ib.nRight = 0 := by
    change X.ib.nRight + Y.ib.nRight = Y.ib.nRight at hR
    omega
  have hY : Y.ib.nLeft = 0 := by
    change X.ib.nLeft + Y.ib.nLeft = X.ib.nLeft at hL
    omega
  have : IsEmpty (Fin X.ib.nRight) := by rw [hX]; infer_instance
  refine ⟨ContinuousMap.id _, ⟨fun x => x.elim isEmptyElim isEmptyElim, Topology.IsQuotientMap.id, fun x y =>
    ⟨fun hxy => (show x = y from hxy) ▸ Relation.EqvGen.refl x, fun hxy => ?_⟩,
    fun β hβ _ => ⟨β, hβ,
      SkeinCube.mem_isotopicBalls_self (M := (X.F ⊕ Y.F) × Icc (-1 : ℝ) 1)
        (SkeinCube.isTameBall_of_mem_orientedCharts (X.o.sum Y.o) hβ)⟩,
    Equiv.subtypeUnivEquiv fun _ i => isEmptyElim i, fun _ _ => rfl⟩, fun i t => ?_, fun j t => ?_⟩
  · induction hxy with
    | rel _ _ hr => exact isEmptyElim hr.choose
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · have hi : Fin.castAdd Y.ib.nLeft (Fin.cast hL i) = i := Fin.ext rfl
    have he := IndexedSurface.sum_edges_inl_castAdd X Y (Fin.cast hL i)
    rw [hi] at he
    rw [he]
    rfl
  · have hj : Fin.natAdd X.ib.nRight (Fin.cast hR j) = j := Fin.ext (by simp [hX])
    have he := IndexedSurface.sum_edges_inr_natAdd X Y (Fin.cast hR j)
    rw [hj] at he
    rw [he]
    rfl

/-- In any realisation of `Cob₁,₁` the empty surface and a nonempty closed surface are different
morphisms `0 → 0`.
Catalogue: qt-def-cobordism-category-of-bordered-surfaces-source-category-of-a. -/
theorem BorderedCobordismCategory.toHom_emptySurface_ne {C : Type*} [Category C]
    [MonoidalCategory C] [SymmetricCategory C] (Cob : BorderedCobordismCategory (𝓡∂ 2) C)
    (X : IndexedSurface (𝓡∂ 2))
    [Nonempty X.F] (hk : statedEmptySurface.ib.nLeft = X.ib.nLeft)
    (hl : statedEmptySurface.ib.nRight = X.ib.nRight) :
    Cob.toHom statedEmptySurface ≠
      eqToHom (congrArg Cob.obj hk) ≫ Cob.toHom X ≫ eqToHom (congrArg Cob.obj hl.symm) :=
  fun h => not_isHomeomorphic_emptySurface X ((Cob.toHom_eq_iff _ _ hk hl).mp h)

end Surfaces

namespace FinBim

variable {K : Type} [Field K]

/-- The regular `(A, A)`-bimodule `A`. -/
abbrev regular (A : Type) [Ring A] [Algebra K A] : Bimodule K A A where
  V := A
  left := Algebra.lsmul K K A
  right := Algebra.lsmul K K A
  commute a a' := LinearMap.ext fun x => (mul_assoc a x a'.unop).symm

/-- The `(K, K)`-bimodule `V` with both actions scalar. -/
abbrev scalar (V : Type) [AddCommGroup V] [Module K V] : Bimodule K K K where
  V := V
  left := Algebra.lsmul K K V
  right := (Algebra.lsmul K K V).comp (AlgEquiv.toOpposite K K).symm.toAlgHom
  commute a a' := LinearMap.ext fun x => smul_comm a ((AlgEquiv.toOpposite K K).symm a') x

variable {A₁ A₂ : Type} [Ring A₁] [Algebra K A₁] [Ring A₂] [Algebra K A₂]

/-- `M ⊗_A A ≅ M`: the regular bimodule is a unit for the relative tensor product.
Catalogue: qt-def-the-category-uq2-sl2-finbim. -/
theorem isTensor_regular (M : Bimodule K A₁ A₂) : M.IsTensor (regular A₂) M := by
  let g : A₂ →ₗ[K] Module.End K M.V :=
    M.right.toLinearMap ∘ₗ (MulOpposite.opLinearEquiv K).toLinearMap
  let φ : M.V ⊗[K] A₂ →ₗ[K] M.V := TensorProduct.lift g.flip
  have hφ : ∀ v a, φ (v ⊗ₜ a) = M.right (.op a) v := fun _ _ => rfl
  have hker : balancing M (regular A₂) ≤ LinearMap.ker φ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, v, b, rfl⟩
    change φ (M.right (.op a) v ⊗ₜ b - v ⊗ₜ (a * b)) = 0
    rw [map_sub, hφ, hφ, MulOpposite.op_mul, map_mul, Module.End.mul_apply, sub_self]
  let ψ := (balancing M (regular A₂)).liftQ φ hker
  let χ : M.V →ₗ[K] M.V ⊗[K] A₂ ⧸ balancing M (regular A₂) :=
    (balancing M (regular A₂)).mkQ ∘ₗ (TensorProduct.mk K M.V A₂).flip 1
  have hψ : ∀ v a, ψ (Submodule.Quotient.mk (v ⊗ₜ a)) = M.right (.op a) v := fun _ _ => rfl
  refine ⟨LinearEquiv.ofLinearMap (f := ψ) (g := χ) ?_ ?_, ?_, ?_⟩
  · refine LinearMap.ext fun v => ?_
    change ψ (Submodule.Quotient.mk (v ⊗ₜ 1)) = v
    rw [hψ, MulOpposite.op_one, map_one, Module.End.one_apply]
  · refine Submodule.linearMap_qext _ (TensorProduct.ext' fun v a => ?_)
    change χ (ψ (Submodule.Quotient.mk (v ⊗ₜ a))) = Submodule.Quotient.mk (v ⊗ₜ a)
    rw [hψ]
    change Submodule.Quotient.mk (M.right (.op a) v ⊗ₜ (1 : A₂)) = _
    exact (Submodule.Quotient.eq _).mpr (Submodule.subset_span ⟨a, v, 1, by
      change _ = _ - v ⊗ₜ (a * 1)
      rw [mul_one]⟩)
  · intro a v b
    change ψ _ = M.left a (ψ _)
    rw [hψ, hψ]
    exact (LinearMap.congr_fun (M.commute a (.op b)) v).symm
  · intro c v b
    change ψ (Submodule.Quotient.mk (v ⊗ₜ (b * c.unop))) = M.right c (ψ _)
    rw [hψ, hψ, MulOpposite.op_mul, MulOpposite.op_unop, map_mul, Module.End.mul_apply]

/-- The infinite direct sum `K^{(ℕ)}` of lines is a direct sum of finite-dimensional bimodules
(it is not finite-dimensional itself).
Catalogue: qt-def-the-category-uq2-sl2-finbim. -/
theorem isFinDimSum_scalar_finsupp : (scalar (K := K) (ℕ →₀ K)).IsFinDimSum := by
  refine ⟨ℕ, fun i => LinearMap.range (Finsupp.lsingle i), ?_,
    fun i => ⟨Module.Finite.range (Finsupp.lsingle i), ?_, ?_⟩⟩
  · convert (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
      ⟨iSupIndep_range_lsingle ℕ K K, Finsupp.iSup_lsingle_range⟩
  · exact fun a v hv => Submodule.smul_mem _ a hv
  · exact fun a v hv => Submodule.smul_mem _ _ hv

/-- The regular `K[X]`-bimodule is not a direct sum of finite-dimensional sub-bimodules: a
finite-dimensional subspace stable under `K[X]` is killed by a nonzero polynomial, hence is `0`.
Catalogue: qt-def-the-category-uq2-sl2-finbim. -/
theorem not_isFinDimSum_regular_polynomial :
    ¬ (regular (K := K) (Polynomial K)).IsFinDimSum := by
  classical
  rintro ⟨ι, N, hN, hfin⟩
  have hbot : ∀ i, N i = ⊥ := by
    intro i
    obtain ⟨hf, hl, -⟩ := hfin i
    let f : Polynomial K →ₗ[K] Module.End K (N i) :=
      { toFun := fun p => ((regular (K := K) (Polynomial K)).left p).restrict (hl p)
        map_add' := fun p q => LinearMap.ext fun v => Subtype.ext (add_mul p q (v : Polynomial K))
        map_smul' := fun c p => LinearMap.ext fun v =>
          Subtype.ext (smul_mul_assoc c p (v : Polynomial K)) }
    have hker : LinearMap.ker f ≠ ⊥ := fun hker =>
      Module.Finite.not_linearIndependent_of_infinite (f ∘ Polynomial.basisMonomials K)
        ((Polynomial.basisMonomials K).linearIndependent.map' f hker)
    obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    refine eq_bot_iff.mpr fun v hv => (Submodule.mem_bot K).mpr ?_
    have hpv : f p ⟨v, hv⟩ = 0 := by rw [LinearMap.mem_ker.mp hp]; rfl
    exact (mul_eq_zero.mp (congrArg Subtype.val hpv)).resolve_left hp0
  have htop := hN.submodule_iSup_eq_top
  rw [show N = fun _ => ⊥ from funext hbot, iSup_bot] at htop
  exact bot_ne_top htop

open Polynomial

/-- `⟨u₁ ⊗ ⋯ ⊗ u_n, ·⟩` for the character `χ : U → K`, an algebra map `U^{⊗n} → K`. -/
def charTensor {K U : Type} [Field K] [Ring U] [Algebra K U] (χ : U →ₐ[K] K) (n : ℕ) :
    tensorPow K U n →ₐ[K] K :=
  PiTensorProduct.liftAlgHom ((MultilinearMap.mkPiAlgebra K (Fin n) K).compLinearMap
    fun _ => χ.toLinearMap) (by simp) (fun x y => by simp [Finset.prod_mul_distrib])

/-- The Cartan pairing of `ℚ[X]` (`X` playing `K`) with `O = ℚ^{(ℕ)}`: `⟨u, e_b⟩ = u(2^b)`, so
`⟨X^a, e_b⟩ = 2^{ab}` (the torus part of CL (75) at `q = 2`). -/
def cartanPair : ℚ[X] → (ℕ →₀ ℚ) →ₗ[ℚ] ℚ :=
  fun u => Finsupp.linearCombination ℚ fun b => u.eval (2 ^ b)

/-- `u ↦ ⟨u₁ ⊗ ⋯ ⊗ u_n, x⟩` for the Cartan pairing. -/
abbrev cartanCoeff {n : ℕ} (x : ⨂[ℚ]^n (ℕ →₀ ℚ)) (u : Fin n → ℚ[X]) : ℚ :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℚ (Fin n) ℚ).compLinearMap (cartanPair ∘ u)) x

/-- The line `ℚ_c` on which `X` acts by `c`, a `(ℚ[X]^{⊗1}, ℚ[X]^{⊗0})`-bimodule. -/
def charLine (c : ℚ) : Bimodule ℚ (tensorPow ℚ ℚ[X] 1) (tensorPow ℚ ℚ[X] 0) where
  V := ℚ
  left := (Algebra.lsmul ℚ ℚ ℚ).comp (charTensor (aeval c) 1)
  right := (Algebra.lsmul ℚ ℚ ℚ).comp
    ((AlgEquiv.toOpposite ℚ ℚ).symm.toAlgHom.comp (AlgHom.op (charTensor (aeval c) 0)))
  commute _ _ := LinearMap.ext fun x => mul_left_comm _ _ x

/-- The line on which `X` acts by `2^b` is integrable for the Cartan pairing: its coefficient is
`⟨·, e_b⟩`.
Catalogue: qt-def-the-category-uq2-sl2-finbim. -/
theorem isIntegrable_charLine_two_pow (b : ℕ) : (charLine (2 ^ b)).IsIntegrable cartanPair := by
  refine ⟨⟨Unit, fun _ => ⊤, ?_, fun _ => ⟨show FiniteDimensional ℚ (⊤ : Submodule ℚ ℚ) from
    inferInstance, fun _ _ _ => trivial, fun _ _ _ => trivial⟩⟩, fun v φ => ?_, fun v φ => ?_⟩
  · convert (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
      ⟨iSupIndep_subsingleton (fun _ : Unit => (⊤ : Submodule ℚ (charLine (2 ^ b)).V)),
        iSup_const⟩
  · have : (fun u => φ ((charLine (2 ^ b)).left (PiTensorProduct.tprod ℚ u) v)) =
        φ v • cartanCoeff (PiTensorProduct.tprod ℚ fun _ : Fin 1 => Finsupp.single b 1) := by
      funext u
      change φ (charTensor (aeval (2 ^ b : ℚ)) 1 (PiTensorProduct.tprod ℚ u) • v) = _
      change φ (PiTensorProduct.lift _ (PiTensorProduct.tprod ℚ u) • v) = _
      simp [cartanCoeff, cartanPair, mul_comm]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · have : (fun u => φ ((charLine (2 ^ b)).right (.op (PiTensorProduct.tprod ℚ u)) v)) =
        φ v • cartanCoeff (PiTensorProduct.tprod ℚ (Fin.elim0 : Fin 0 → ℕ →₀ ℚ)) := by
      funext u
      change φ (charTensor (aeval (2 ^ b : ℚ)) 0 (PiTensorProduct.tprod ℚ u) • v) = _
      change φ (PiTensorProduct.lift _ (PiTensorProduct.tprod ℚ u) • v) = _
      simp [cartanCoeff]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- The character `a ↦ c^a` of `Multiplicative ℕ`. -/
def powChar (c : ℚ) : Multiplicative ℕ →* ℚ where
  toFun a := c ^ a.toAdd
  map_one' := by simp
  map_mul' a a' := by simp [pow_add]

/-- The sign-twisted line (`X ↦ -1`) is not integrable for the Cartan pairing, though it is a
finite-dimensional bimodule: `a ↦ (-1)^a` is not a combination of the characters `a ↦ 2^{ab}`
(Dedekind). The analogue of CL's type `-1` line `K₋`, which no identity can absorb.
Catalogue: qt-def-the-category-uq2-sl2-finbim. -/
theorem not_isIntegrable_signLine : ¬ (charLine (-1)).IsIntegrable cartanPair := by
  rintro ⟨-, hL, -⟩
  let L := LinearMap.funLeft ℚ ℚ fun (a : Multiplicative ℕ) (_ : Fin 1) => (X : ℚ[X]) ^ a.toAdd
  have hspan := Submodule.mem_map_of_mem (f := L)
    (hL (show (charLine (-1)).V from (1 : ℚ)) (LinearMap.id : ℚ →ₗ[ℚ] ℚ))
  have hle : Submodule.map L (Submodule.span ℚ (range fun x : ⨂[ℚ]^1 (ℕ →₀ ℚ) => cartanCoeff x)) ≤
      Submodule.span ℚ ((fun f : Multiplicative ℕ →* ℚ => (f : Multiplicative ℕ → ℚ)) ''
        range fun b : ℕ => powChar (2 ^ b)) := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    induction x using PiTensorProduct.induction_on with
    | smul_tprod r f =>
      have : L (cartanCoeff (r • PiTensorProduct.tprod ℚ f)) =
          ∑ b ∈ (f 0).support, (r * f 0 b) • ((powChar (2 ^ b) : Multiplicative ℕ →* ℚ) :
            Multiplicative ℕ → ℚ) := by
        funext a
        simp [L, LinearMap.funLeft_apply, cartanCoeff, cartanPair, Finsupp.linearCombination_apply,
          Finsupp.sum, Finset.mul_sum, powChar, ← pow_mul, mul_assoc]
      rw [this]
      exact Submodule.sum_mem _ fun b _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨b, rfl⟩, rfl⟩)
    | add x y hx hy =>
      have : L (cartanCoeff (x + y)) = L (cartanCoeff x) + L (cartanCoeff y) := by
        rw [← map_add]
        congr 1
        funext u
        simp [cartanCoeff]
      rw [this]
      exact add_mem hx hy
  have hmem := hle hspan
  refine (linearIndependent_monoidHom (Multiplicative ℕ) ℚ).notMem_span_image
    (s := range fun b : ℕ => powChar (2 ^ b)) (x := powChar (-1)) ?_ (by
      convert hmem using 1
      funext a
      change _ = charTensor (aeval (-1 : ℚ)) 1 (PiTensorProduct.tprod ℚ fun _ => X ^ a.toAdd) * 1
      change _ = PiTensorProduct.lift _ (PiTensorProduct.tprod ℚ fun _ => X ^ a.toAdd) * 1
      simp [powChar])
  rintro ⟨b, hb⟩
  have h1 := DFunLike.congr_fun hb (Multiplicative.ofAdd 1)
  simp only [powChar, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, pow_one] at h1
  have : (0 : ℚ) < 2 ^ b := by positivity
  linarith

end FinBim

section Bar

variable {F : Type*} [TopologicalSpace F] {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [ChartedSpace H F]

/-- Two ends over `e_l` with the upper one (larger `y`) higher are upward ordered.
Catalogue: qt-con-from-a-boundary-m-tangle-to-its-associated-boundary-s-tangle. -/
theorem isUpwardOrdered_pair (h : F ≃ₜ I × I) (p q : F × Icc (-1 : ℝ) 1) (a b : I)
    (hp : h p.1 = (0, a)) (hq : h q.1 = (0, b)) (hab : a < b) (hpq : (p.2 : ℝ) < q.2) :
    ArcMarkedSurface.IsUpwardOrdered h {p, q} := by
  rintro x (rfl | rfl) y (rfl | rfl) - hxy <;> simp only [hp, hq] at hxy
  · exact (lt_irrefl _ hxy).elim
  · exact hpq
  · exact (lt_asymm hab hxy).elim
  · exact (lt_irrefl _ hxy).elim

/-- Two ends over `e_l` with the upper one lower are not upward ordered.
Catalogue: qt-con-from-a-boundary-m-tangle-to-its-associated-boundary-s-tangle. -/
theorem not_isUpwardOrdered_pair (h : F ≃ₜ I × I) (p q : F × Icc (-1 : ℝ) 1) (a b : I)
    (hp : h p.1 = (0, a)) (hq : h q.1 = (0, b)) (hab : a < b) (hpq : (q.2 : ℝ) < p.2) :
    ¬ ArcMarkedSurface.IsUpwardOrdered h {p, q} := fun H =>
  lt_asymm hpq (H p (Or.inl rfl) q (Or.inr rfl) (by rw [hp, hq]) (by rw [hp, hq]; exact hab))

/-- `γ̄` is empty exactly when `γ` is.
Catalogue: qt-con-from-a-boundary-m-tangle-to-its-associated-boundary-s-tangle. -/
theorem isBar_range_nonempty_iff {𝓝 : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E]
    [Fact (Module.finrank ℝ E = 2)] {B : ArcMarkedSurface 𝓝 F}
    {eL eR : B.Edge} {hB : (B.IsPuncturedPolygon 2 0 ∧ eL ≠ eR)}
    [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
    {o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)} {hS : B.IsPositive o}
    {h : F ≃ₜ I × I}
    {γ : B.Tangle} {β : StatedSkein.SquareTangle} (hγ : γ.IsBar hB o hS h β) :
    (range β.toFun).Nonempty ↔ γ.ribbon.Nonempty := by
  obtain ⟨-, γ', ⟨φ, hφ⟩, -, ψ, -, hβ⟩ := hγ
  rw [hβ, Set.image_nonempty, ← hφ.2.1, Set.image_nonempty]

/-- The empty tangle is a bar of the empty square tangle, for any `h` meeting the edge conditions
of a positive bigon (`e_l` down `{0} × I`, `e_r` up `{1} × I`).
Catalogue: qt-con-from-a-boundary-m-tangle-to-its-associated-boundary-s-tangle. -/
theorem isBar_of_ribbon_eq_empty {𝓝 : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E]
    [Fact (Module.finrank ℝ E = 2)] {B : ArcMarkedSurface 𝓝 F}
    {eL eR : B.Edge} (hB : (B.IsPuncturedPolygon 2 0 ∧ eL ≠ eR))
    [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
    (o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)) (hS : B.IsPositive o)
    (h : F ≃ₜ I × I)
    (hL : ∀ t, h (B.edge eL t) = (0, σ t)) (hR : ∀ t, h (B.edge eR t) = (1, t))
    (γ : B.Tangle) [IsEmpty γ.κ] (hγ : γ.ribbon = ∅) (β : StatedSkein.SquareTangle)
    (hβ : range β.toFun = ∅) : γ.IsBar hB o hS h β := by
  refine ⟨fun t => ⟨hL t, hR t⟩, γ, ⟨ContinuousMap.id _,
    ⟨ContinuousMap.HomotopicWith.refl _ ⟨⟨Homeomorph.refl _, rfl⟩, fun _ _ hx => hx,
      fun _ _ _ _ _ h => h, γ, ?_⟩, ?_, ?_⟩⟩, fun x ⟨a, _⟩ => isEmptyElim a,
    ⟨fun p => (p.2 : ℝ), by fun_prop⟩, fun _ _ _ hab => hab, ?_⟩
  · rw [ContinuousMap.coe_id, image_id]
  · rw [ContinuousMap.coe_id, image_id]
  · rw [ContinuousMap.coe_id, image_id]
  · rw [hβ, hγ, image_empty]

end Bar

namespace StatedSkein

variable {K U : Type} [Field K] [Algebra ℤ[T;T⁻¹] K] [Ring U] [Algebra K U]
  (pair : U → QuantumSLTwo ℤ[T;T⁻¹] (sqrtQ ^ 4) →ₗ[ℤ[T;T⁻¹]] K)

/-- `q^{1/2}` is the variable `T` of `ℤ[T, T⁻¹]`.
Catalogue: qt-con-the-stated-skein-tqft-functor-s-cob1-1-uq2-sl2-finbim. -/
theorem sqrtQ_val : (sqrtQ : ℤ[T;T⁻¹]) = T 1 := rfl

omit [Ring U] [Algebra K U] in
/-- `⟨u₁ ⊗ ⋯ ⊗ u_n, f₁ ⊗ ⋯ ⊗ f_n⟩ = ∏ᵢ ⟨uᵢ, fᵢ⟩`, factor by factor.
Catalogue: qt-con-the-stated-skein-tqft-functor-s-cob1-1-uq2-sl2-finbim. -/
theorem pairEval_tprod {n : ℕ} (u : Fin n → U) (f : Fin n → QuantumSLTwo ℤ[T;T⁻¹] (sqrtQ ^ 4)) :
    pairEval pair u (PiTensorProduct.tprod ℤ[T;T⁻¹] f) = ∏ i, pair (u i) (f i) := by
  simp [pairEval, MultilinearMap.mkPiAlgebra_apply]

omit [Ring U] [Algebra K U] in
/-- `U^{⊗0} = K` pairs with `O^{⊗0} = R` through the unit: `⟨∅, ∅⟩ = 1`.
Catalogue: qt-con-the-stated-skein-tqft-functor-s-cob1-1-uq2-sl2-finbim. -/
theorem pairEval_zero (u : Fin 0 → U) (f : Fin 0 → QuantumSLTwo ℤ[T;T⁻¹] (sqrtQ ^ 4)) :
    pairEval pair u (PiTensorProduct.tprod ℤ[T;T⁻¹] f) = 1 := by
  simp [pairEval, MultilinearMap.mkPiAlgebra_apply]

/-- The TQFT sends homeomorphic surfaces to the same bimodule class.
Catalogue: qt-con-the-stated-skein-tqft-functor-s-cob1-1-uq2-sl2-finbim. -/
theorem SkeinTQFT.toHom_bimod_eq_of_isHomeomorphic [IsFractionRing ℤ[T;T⁻¹] K] {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {𝓝 : ModelWithCorners ℝ E H}
    [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 2)]
    {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C] {D : Type*} [Category D]
    [MonoidalCategory D] [SymmetricCategory D] {Cob : BorderedCobordismCategory 𝓝 C}
    {Bim : FinBimCategory K U pair D} {B : IndexedSurface 𝓝}
    {bL bR : B.S.Edge} (S : SkeinTQFT pair Cob Bim B bL bR) (X Y : IndexedSurface 𝓝)
    (hk : X.ib.nLeft = Y.ib.nLeft) (hl : X.ib.nRight = Y.ib.nRight) (hXY : X.IsHomeomorphic Y) :
    Bim.toHom _ _ (S.bimod X) (S.bimod_isIntegrable X) =
      eqToHom (congrArg (fun n => Bim.obj n (S.objModule n) (S.objModule_isIntegrable n)) hk) ≫
        Bim.toHom _ _ (S.bimod Y) (S.bimod_isIntegrable Y) ≫
        eqToHom (congrArg (fun n => Bim.obj n (S.objModule n) (S.objModule_isIntegrable n))
          hl).symm := by
  have h1 := congrArg S.toFunctor.map ((Cob.toHom_eq_iff X Y hk hl).mpr hXY)
  rw [S.map_toHom, Functor.map_comp, Functor.map_comp, S.map_toHom, eqToHom_map, eqToHom_map,
    eqToHom_comp_iff, comp_eqToHom_iff] at h1
  rw [h1]
  simp

/-- The TQFT sends an identity surface to the identity class: `[K ⊗_R S(X)] = 𝟙`.
Catalogue: qt-con-the-stated-skein-tqft-functor-s-cob1-1-uq2-sl2-finbim. -/
theorem SkeinTQFT.toHom_bimod_eq_id [IsFractionRing ℤ[T;T⁻¹] K] {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {𝓝 : ModelWithCorners ℝ E H}
    [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 2)]
    {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C] {D : Type*} [Category D]
    [MonoidalCategory D] [SymmetricCategory D] {Cob : BorderedCobordismCategory 𝓝 C}
    {Bim : FinBimCategory K U pair D} {B : IndexedSurface 𝓝}
    {bL bR : B.S.Edge} (S : SkeinTQFT pair Cob Bim B bL bR) (X : IndexedSurface 𝓝)
    (h : X.ib.nLeft = X.ib.nRight) (hX : Cob.toHom X = eqToHom (congrArg Cob.obj h)) :
    Bim.toHom _ _ (S.bimod X) (S.bimod_isIntegrable X) =
      eqToHom (congrArg (fun n => Bim.obj n (S.objModule n) (S.objModule_isIntegrable n)) h) := by
  have h1 := S.map_toHom X
  rw [hX, eqToHom_map, eq_comm, eqToHom_comp_iff, comp_eqToHom_iff] at h1
  rw [h1]
  simp

end StatedSkein

namespace FinBim

/-- The regular `(M₂(ℚ), M₂(ℚ))`-bimodule `M₂(ℚ)`: both actions by matrix multiplication.
Catalogue: qt-def-the-category-uq2-sl2-finbim. -/
def regularMatrixBimodule : Bimodule ℚ (Matrix (Fin 2) (Fin 2) ℚ) (Matrix (Fin 2) (Fin 2) ℚ) :=
  regular (K := ℚ) (Matrix (Fin 2) (Fin 2) ℚ)

variable {K : Type} [Field K]

/-- `K^{⊗n} ≅ K`, the product of the entries. -/
abbrev trivialCounit (n : ℕ) : tensorPow K K n ≃ₐ[K] K :=
  PiTensorProduct.constantBaseRingEquiv (Fin n) K

/-- `V` as a `(K^{⊗n}, K^{⊗m})`-bimodule through `K^{⊗n} ≅ K ≅ K^{⊗m}`. -/
abbrev scalarPow (n m : ℕ) (V : Type) [AddCommGroup V] [Module K V] :
    Bimodule K (tensorPow K K n) (tensorPow K K m) where
  V := V
  left := (Algebra.lsmul K K V).comp (trivialCounit n).toAlgHom
  right := (Algebra.lsmul K K V).comp
    ((AlgEquiv.toOpposite K K).symm.toAlgHom.comp (AlgHom.op (trivialCounit m).toAlgHom))
  commute a a' := LinearMap.ext fun x => smul_comm _ _ x

variable {n m l : ℕ}

/-- Over `K^{⊗n}` the left action is scalar. -/
theorem left_eq_smul (B : Bimodule K (tensorPow K K n) (tensorPow K K m)) (a) (v : B.V) :
    B.left a v = trivialCounit n a • v := by
  conv_lhs => rw [← (trivialCounit (K := K) n).symm_apply_apply a]
  rw [trivialCounit, PiTensorProduct.constantBaseRingEquiv_symm, AlgHom.commutes]
  rfl

/-- Over `K^{⊗m}` the right action is scalar. -/
theorem right_eq_smul (B : Bimodule K (tensorPow K K n) (tensorPow K K m)) (a) (v : B.V) :
    B.right a v = trivialCounit m a.unop • v := by
  have : a = algebraMap K _ (trivialCounit m a.unop) := by
    rw [MulOpposite.algebraMap_apply, trivialCounit, ← PiTensorProduct.constantBaseRingEquiv_symm,
      AlgEquiv.symm_apply_apply, MulOpposite.op_unop]
  conv_lhs => rw [this, AlgHom.commutes]
  rfl

/-- Over `K^{⊗•}` a bimodule class is its dimension. -/
theorem isIso_iff_rank_eq (B B' : Bimodule K (tensorPow K K n) (tensorPow K K m)) :
    B.IsIso B' ↔ Module.rank K B.V = Module.rank K B'.V := by
  refine ⟨fun ⟨e, _⟩ => e.rank_eq, fun h => ?_⟩
  obtain ⟨e⟩ := Module.nonempty_linearEquiv_iff_rank_eq.mpr h
  exact ⟨e, fun a v => by rw [left_eq_smul, left_eq_smul, map_smul],
    fun a v => by rw [right_eq_smul, right_eq_smul, map_smul]⟩

/-- Over `K^{⊗•}` the balancing relations vanish. -/
theorem balancing_eq_bot (B : Bimodule K (tensorPow K K n) (tensorPow K K m))
    (B' : Bimodule K (tensorPow K K m) (tensorPow K K l)) : balancing B B' = ⊥ := by
  refine Submodule.span_eq_bot.mpr ?_
  rintro _ ⟨a, v, v', rfl⟩
  rw [right_eq_smul, left_eq_smul, MulOpposite.unop_op, TensorProduct.smul_tmul, sub_self]

/-- Over `K^{⊗•}`, `[B ⊗ B'] = [B'']` is `dim B'' = dim B · dim B'`. -/
theorem isTensor_iff_rank_eq (B : Bimodule K (tensorPow K K n) (tensorPow K K m))
    (B' : Bimodule K (tensorPow K K m) (tensorPow K K l))
    (B'' : Bimodule K (tensorPow K K n) (tensorPow K K l)) :
    B.IsTensor B' B'' ↔
      Module.rank K B''.V = Module.rank K B.V * Module.rank K B'.V := by
  let q := Submodule.quotEquivOfEqBot _ (balancing_eq_bot B B')
  refine ⟨fun ⟨e, _⟩ => by rw [← e.rank_eq, q.rank_eq, rank_tensorProduct'], fun h => ?_⟩
  obtain ⟨e⟩ := Module.nonempty_linearEquiv_iff_rank_eq.mpr
    ((rank_tensorProduct' (R := K) (S := K) (M := B.V) (M₁ := B'.V)).trans h.symm)
  refine ⟨q.trans e, fun a v v' => ?_, fun a v v' => ?_⟩
  · rw [left_eq_smul, left_eq_smul, ← TensorProduct.smul_tmul', Submodule.Quotient.mk_smul,
      map_smul]
  · rw [right_eq_smul, right_eq_smul, TensorProduct.tmul_smul, Submodule.Quotient.mk_smul,
      map_smul]

/-- `K^{(ι)}` with the scalar actions is a direct sum of lines. -/
theorem isFinDimSum_scalarPow_finsupp (ι : Type) :
    (scalarPow (K := K) n m (ι →₀ K)).IsFinDimSum := by
  refine ⟨ι, fun i => LinearMap.range (Finsupp.lsingle i), ?_,
    fun i => ⟨Module.Finite.range (Finsupp.lsingle i), ?_, ?_⟩⟩
  · convert (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
      ⟨iSupIndep_range_lsingle ι K K, Finsupp.iSup_lsingle_range⟩
  · exact fun a v hv => Submodule.smul_mem _ _ hv
  · exact fun a v hv => Submodule.smul_mem _ _ hv

/-- The pairing `⟨u, x⟩ = u x` of `K` with itself. -/
abbrev trivialPair (K : Type) [Field K] : K → K →ₗ[K] K := fun u => LinearMap.mulLeft K u

/-- For the trivial pairing every direct sum of finite-dimensional bimodules over `K^{⊗•}` is
integrable. -/
theorem isIntegrable_trivialPair (B : Bimodule K (tensorPow K K n) (tensorPow K K m))
    (hB : B.IsFinDimSum) : B.IsIntegrable (trivialPair K) := by
  refine ⟨hB, fun v φ => ?_, fun v φ => ?_⟩
  · have : (fun u => φ (B.left (PiTensorProduct.tprod K u) v)) =
        φ v • fun u : Fin n → K => PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra K (Fin n)
          K).compLinearMap (trivialPair K ∘ u)) (PiTensorProduct.tprod K fun _ => 1) := by
      funext u
      rw [left_eq_smul]
      simp [mul_comm]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · have : (fun u => φ (B.right (.op (PiTensorProduct.tprod K u)) v)) =
        φ v • fun u : Fin m → K => PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra K (Fin m)
          K).compLinearMap (trivialPair K ∘ u)) (PiTensorProduct.tprod K fun _ => 1) := by
      funext u
      rw [right_eq_smul]
      simp [mul_comm]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- `dim K^{(κ.out)} = κ`. -/
theorem rank_scalarPow_out (κ : Cardinal.{0}) :
    Module.rank K (scalarPow (K := K) n m (κ.out →₀ K)).V = κ := by
  change Module.rank K (κ.out →₀ K) = κ
  rw [rank_finsupp_self', Cardinal.mk_out]

end FinBim

/-- The realising category of `K-finBim` for `U = K`: objects `(n, dim M)`, morphisms the
dimensions `λ`, composition and `⊗` the product, `(n, κ) ⊗ (m, κ') = (n + m, κ κ')`, every
structure isomorphism `1`. -/
def TrivialFinBim : Type 1 := ℕ × Cardinal.{0}

/-- `a · 1 = 1 · a`. -/
theorem TrivialFinBim.mul_one_eq (a : Cardinal.{0}) : a * 1 = 1 * a :=
  (mul_one a).trans (one_mul a).symm

/-- `a b c · 1 = 1 · a (b c)`. -/
theorem TrivialFinBim.mul_assoc_eq (a b c : Cardinal.{0}) : a * b * c * 1 = 1 * (a * (b * c)) := by
  rw [mul_one, one_mul, mul_assoc]

instance : Category TrivialFinBim where
  Hom _ _ := Cardinal.{0}
  id _ := (1 : Cardinal.{0})
  comp f g := (show Cardinal.{0} from f) * (show Cardinal.{0} from g)
  id_comp f := one_mul (show Cardinal.{0} from f)
  comp_id f := mul_one (show Cardinal.{0} from f)
  assoc f g h := mul_assoc (show Cardinal.{0} from f) g h

/-- The isomorphism `1 : X ≅ Y`. -/
def TrivialFinBim.oneIso (X Y : TrivialFinBim) : X ≅ Y :=
  ⟨(1 : Cardinal.{0}), (1 : Cardinal.{0}), mul_one (1 : Cardinal.{0}), mul_one (1 : Cardinal.{0})⟩

instance : MonoidalCategory TrivialFinBim where
  tensorObj X Y := show ℕ × Cardinal.{0} from
    ((show ℕ × Cardinal.{0} from X).1 + (show ℕ × Cardinal.{0} from Y).1,
      (show ℕ × Cardinal.{0} from X).2 * (show ℕ × Cardinal.{0} from Y).2)
  whiskerLeft _ _ _ f := f
  whiskerRight f _ := f
  tensorHom f g := (show Cardinal.{0} from f) * (show Cardinal.{0} from g)
  tensorUnit := show ℕ × Cardinal.{0} from (0, 1)
  associator _ _ _ := TrivialFinBim.oneIso _ _
  leftUnitor _ := TrivialFinBim.oneIso _ _
  rightUnitor _ := TrivialFinBim.oneIso _ _
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := mul_one (1 : Cardinal.{0})
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := mul_mul_mul_comm (show Cardinal.{0} from f₁) f₂ g₁ g₂
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f₁ f₂ f₃ := TrivialFinBim.mul_assoc_eq f₁ f₂ f₃
  leftUnitor_naturality f := TrivialFinBim.mul_one_eq f
  rightUnitor_naturality f := TrivialFinBim.mul_one_eq f
  pentagon _ _ _ _ := by
    change (1 : Cardinal.{0}) * (1 * 1) = 1 * 1
    rw [mul_one, mul_one]
  triangle _ _ := mul_one (1 : Cardinal.{0})

instance : SymmetricCategory TrivialFinBim where
  braiding _ _ := TrivialFinBim.oneIso _ _
  braiding_naturality_right _ _ _ f := TrivialFinBim.mul_one_eq f
  braiding_naturality_left f _ := TrivialFinBim.mul_one_eq f
  hexagon_forward _ _ _ := rfl
  hexagon_reverse _ _ _ := rfl
  symmetry _ _ := mul_one (1 : Cardinal.{0})

open FinBim in
/-- `K-finBim` for the trivial algebra `U = K = ℚ`: every bimodule over `ℚ^{⊗•} ≅ ℚ` is a vector
space with scalar actions, classified by its dimension; the degenerate choice of `U`. -/
def trivialFinBimCategory : FinBimCategory ℚ ℚ (trivialPair ℚ) TrivialFinBim where
  obj n M _ := show ℕ × Cardinal.{0} from (n, Module.rank ℚ M.V)
  obj_eq_iff n M M' _ _ := ⟨fun h => (isIso_iff_rank_eq M M').mpr (congrArg Prod.snd h),
    fun h => by
      change (n, Module.rank ℚ M.V) = (n, Module.rank ℚ M'.V)
      rw [(isIso_iff_rank_eq M M').mp h]⟩
  obj_injective _ _ _ _ _ _ h := congrArg Prod.fst h
  exists_obj X := ⟨(show ℕ × Cardinal.{0} from X).1,
    scalarPow 0 _ ((show ℕ × Cardinal.{0} from X).2.out →₀ ℚ),
    isIntegrable_trivialPair _ (isFinDimSum_scalarPow_finsupp _),
    Prod.ext rfl (rank_scalarPow_out _)⟩
  toHom {_ _ _ _} _ _ B _ := (Module.rank ℚ B.V : Cardinal.{0})
  toHom_eq_iff B B' _ _ := (isIso_iff_rank_eq B B').symm
  exists_toHom {n m _ _ _ _} f := ⟨scalarPow n m ((show Cardinal.{0} from f).out →₀ ℚ),
    isIntegrable_trivialPair _ (isFinDimSum_scalarPow_finsupp _), rank_scalarPow_out _⟩
  toHom_comp B B' B'' _ _ _ h := (isTensor_iff_rank_eq B B' B'').mp h
  tensorObjIso _ _ _ _ := TrivialFinBim.oneIso _ _
  toHom_tensor _ _ _ _ _ _ _ _ B B' B'' _ _ _ hBt := by
    obtain ⟨e, -⟩ := hBt
    change Module.rank ℚ B''.V = 1 * (Module.rank ℚ B.V * Module.rank ℚ B'.V * 1)
    rw [one_mul, mul_one, ← e.rank_eq, rank_tensorProduct']
  braiding_eq _ _ _ _ _ _ J _ P _ hJ hP := by
    obtain ⟨e, -⟩ := hP
    change (1 : Cardinal.{0}) = 1 * (Module.rank ℚ P.V * 1)
    rw [one_mul, mul_one, ← e.rank_eq]
    exact hJ.symm

namespace FinBim

/-- In any realisation of `K-finBim` (`U = K`), the line and the zero bimodule are different
morphisms `(n, [M]) → (m, [M'])`: classes of bimodules of different dimension are not identified.
Catalogue: qt-def-the-category-uq2-sl2-finbim. -/
theorem _root_.FinBimCategory.toHom_line_ne_toHom_zero {K : Type} [Field K] {D : Type*}
    [Category D] [MonoidalCategory D] [SymmetricCategory D]
    (Bim : FinBimCategory K K (trivialPair K) D)
    {n m : ℕ} {M : Bimodule K (tensorPow K K 0) (tensorPow K K n)}
    {M' : Bimodule K (tensorPow K K 0) (tensorPow K K m)} (hM : M.IsIntegrable (trivialPair K))
    (hM' : M'.IsIntegrable (trivialPair K)) :
    Bim.toHom hM hM' (scalarPow n m (Unit →₀ K))
        (isIntegrable_trivialPair _ (isFinDimSum_scalarPow_finsupp _)) ≠
      Bim.toHom hM hM' (scalarPow n m (Empty →₀ K))
        (isIntegrable_trivialPair _ (isFinDimSum_scalarPow_finsupp _)) := by
  intro h
  have hr := (isIso_iff_rank_eq _ _).mp ((Bim.toHom_eq_iff _ _ _ _).mp h)
  change Module.rank K (Unit →₀ K) = Module.rank K (Empty →₀ K) at hr
  simp at hr

end FinBim

namespace IndexedSurface

/-- The empty surface is homeomorphic to itself, so `IsHomeomorphic` is not ⸤always False⸥. The
junk ⸤always True⸥ is excluded only in hypothesis form on the input, by
`not_isHomeomorphic_emptySurface` (no surface with nonempty carrier is constructible here).
Catalogue: qt-def-cobordism-category-of-bordered-surfaces-source-category-of-a. -/
theorem isHomeomorphic_emptySurface : statedEmptySurface.IsHomeomorphic statedEmptySurface :=
  isHomeomorphic_refl _

/-- The empty surface glued along no edges to itself is the composite `∅ ⊔ ∅`, so `IsComposite`
is not ⸤always False⸥. The junk ⸤always True⸥ is excluded only in hypothesis form on the input, by
`not_isComposite_emptySurface`.
Catalogue: qt-def-cobordism-category-of-bordered-surfaces-source-category-of-a. -/
theorem isComposite_emptySurface :
    statedEmptySurface.IsComposite statedEmptySurface (statedEmptySurface.sum statedEmptySurface)
      rfl rfl rfl :=
  isComposite_sum _ _ _ _ _

/-- Two empty surfaces glue to no surface with nonempty carrier: the gluing map is a quotient map,
hence onto (hypothesis on the input `Z`).
Catalogue: qt-def-cobordism-category-of-bordered-surfaces-source-category-of-a. -/
theorem not_isComposite_emptySurface (Z : IndexedSurface (𝓡∂ 2)) [Nonempty Z.F] (h hL hR) :
    ¬ statedEmptySurface.IsComposite statedEmptySurface Z h hL hR := by
  rintro ⟨π, hg, -⟩
  obtain ⟨y⟩ := ‹Nonempty Z.F›
  obtain ⟨x | x, -⟩ := hg.2.1.surjective y <;> exact (isEmpty_statedEmptyHalfPlane.false x).elim

/-- If `X` and `Y` each have one left edge, `X ⊔ Y` has two: not the value `1` of the junk answers
`X` or `Y`, nor the `0` of the empty surface (hypothesis form on the input: no surface with edges
is constructible here).
Catalogue: qt-def-cobordism-category-of-bordered-surfaces-source-category-of-a. -/
theorem sum_nLeft_eq_two {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {𝓝 : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E]
    [Fact (Module.finrank ℝ E = 2)] (X Y : IndexedSurface 𝓝)
    (hX : X.ib.nLeft = 1) (hY : Y.ib.nLeft = 1) : (X.sum Y).ib.nLeft = 2 := by
  change X.ib.nLeft + Y.ib.nLeft = 2
  omega

namespace reindexRight

/-- Renumbering the two right edges of `X` by the swap makes the new `e^R_0` the old `e^R_1`: not
the old `e^R_0`, as a reindexing that ignored `τ` would give (hypothesis form on the input: no
surface with two right edges is constructible here).
Catalogue: qt-def-cobordism-category-of-bordered-surfaces-source-category-of-a. -/
theorem edges_swap {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {𝓝 : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E]
    [Fact (Module.finrank ℝ E = 2)] (X : IndexedSurface 𝓝)
    (h : X.ib.nRight = 2) :
    (X.reindexRight ((finCongr h).trans (Equiv.swap 0 1))).ib.edges (.inr (0 : Fin 2)) =
      X.ib.edges (.inr (Fin.cast h.symm 1)) := by
  change X.ib.edges (.inr ((finCongr h).symm (Equiv.swap (0 : Fin 2) 1 0))) = _
  simp

end reindexRight

end IndexedSurface

namespace FinBim

/-- `U^{⊗1}` for `U = ℚ²` has dimension `2` over `ℚ`: not the one-point type (dimension `0`) nor
the base field (dimension `1`).
Catalogue: qt-def-the-category-uq2-sl2-finbim. -/
theorem finrank_tensorPow_one : Module.finrank ℚ (tensorPow ℚ (Fin 2 → ℚ) 1) = 2 :=
  (PiTensorProduct.subsingletonEquiv (R := ℚ) (s := fun _ : Fin 1 => Fin 2 → ℚ)
    0).finrank_eq.trans (Module.finrank_fin_fun ℚ)

/-- Two lines over `ℚ^{⊗0}` are isomorphic bimodules, a line and the zero bimodule are not:
`IsIso` is neither ⸤always False⸥ nor ⸤always True⸥.
Catalogue: qt-def-the-category-uq2-sl2-finbim. -/
theorem isIso_scalarPow_line :
    Bimodule.IsIso (scalarPow (K := ℚ) 0 0 (Unit →₀ ℚ)) (scalarPow 0 0 (Fin 1 →₀ ℚ)) ∧
      ¬ Bimodule.IsIso (scalarPow (K := ℚ) 0 0 (Unit →₀ ℚ)) (scalarPow 0 0 (Empty →₀ ℚ)) := by
  refine ⟨(isIso_iff_rank_eq _ _).mpr ?_, fun h => ?_⟩
  · change Module.rank ℚ (Unit →₀ ℚ) = Module.rank ℚ (Fin 1 →₀ ℚ)
    simp
  · have hr := (isIso_iff_rank_eq _ _).mp h
    change Module.rank ℚ (Unit →₀ ℚ) = Module.rank ℚ (Empty →₀ ℚ) at hr
    simp at hr

/-- For the regular `(ℚ × ℚ)`-bimodule the balancing submodule is neither `⊥` (it contains the
relation `(0, 1)(1, 0) ⊗ (1, 0) - (0, 1) ⊗ (1, 0)(1, 0)`, sent to `-1` by `x ⊗ y ↦ x₂ y₁`) nor `⊤`
(multiplication kills it and sends `1 ⊗ 1` to `1`).
Catalogue: qt-def-the-category-uq2-sl2-finbim. -/
theorem balancing_regular_prod :
    balancing (regular (K := ℚ) (ℚ × ℚ)) (regular (ℚ × ℚ)) ≠ ⊥ ∧
      balancing (regular (K := ℚ) (ℚ × ℚ)) (regular (ℚ × ℚ)) ≠ ⊤ := by
  constructor
  · intro h
    let g : (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ) :=
      (((0, 1) : ℚ × ℚ) * (1, 0)) ⊗ₜ ((1, 0) : ℚ × ℚ) -
        ((0, 1) : ℚ × ℚ) ⊗ₜ (((1, 0) : ℚ × ℚ) * (1, 0))
    have hg : g ∈ balancing (regular (K := ℚ) (ℚ × ℚ)) (regular (ℚ × ℚ)) :=
      Submodule.subset_span ⟨(1, 0), (0, 1), (1, 0), rfl⟩
    rw [h] at hg
    let φ : (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ) →ₗ[ℚ] ℚ :=
      TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.snd ℚ ℚ ℚ) (LinearMap.fst ℚ ℚ ℚ))
    have h0 := congrArg φ ((Submodule.mem_bot ℚ).mp hg)
    norm_num [φ, g] at h0
  · intro h
    let μ : (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ) →ₗ[ℚ] ℚ × ℚ := TensorProduct.lift (LinearMap.mul ℚ (ℚ × ℚ))
    have hle : balancing (regular (K := ℚ) (ℚ × ℚ)) (regular (ℚ × ℚ)) ≤ LinearMap.ker μ := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨a, v, v', rfl⟩
      change μ ((v * a) ⊗ₜ v' - v ⊗ₜ (a * v')) = 0
      simp [μ, mul_assoc]
    have h1 : ((1 : ℚ × ℚ) ⊗ₜ[ℚ] (1 : ℚ × ℚ)) ∈ LinearMap.ker μ :=
      hle (by rw [h]; exact Submodule.mem_top)
    simp [μ] at h1

/-- The line `ℚ` over `ℚ^{⊗0}` on both sides, tensored with itself, is again the line
(`ℚ ⊗ ℚ ≅ ℚ`), and is not the zero bimodule: `IsExternalTensor` is neither ⸤always False⸥ nor
⸤always True⸥.
Catalogue: qt-def-the-category-uq2-sl2-finbim. -/
theorem isExternalTensor_scalarPow_line :
    Bimodule.IsExternalTensor (scalarPow (K := ℚ) 0 0 ℚ) (scalarPow 0 0 ℚ)
        (scalarPow (0 + 0) (0 + 0) ℚ) ∧
      ¬ Bimodule.IsExternalTensor (scalarPow (K := ℚ) 0 0 ℚ) (scalarPow 0 0 ℚ)
        (scalarPow (0 + 0) (0 + 0) (Empty →₀ ℚ)) := by
  refine ⟨⟨TensorProduct.lid ℚ ℚ, fun u u' v v' => ?_, fun u u' v v' => ?_⟩, ?_⟩
  · simp
  · simp
  · rintro ⟨e, -⟩
    have hr := e.rank_eq
    rw [rank_tensorProduct'] at hr
    simp at hr

/-- The line `ℚ` over `ℚ^{⊗2}` on the right is its own renumbering by the swap (the right action
is by the product of the factors, which the swap keeps), and is not renumbered into the zero
bimodule: `IsReindexRight` is neither ⸤always False⸥ nor ⸤always True⸥.
Catalogue: qt-def-the-category-uq2-sl2-finbim. -/
theorem isReindexRight_scalarPow_line :
    Bimodule.IsReindexRight (Equiv.swap (0 : Fin 2) 1) (scalarPow (K := ℚ) 0 2 ℚ)
        (scalarPow 0 2 ℚ) ∧
      ¬ Bimodule.IsReindexRight (Equiv.swap (0 : Fin 2) 1) (scalarPow (K := ℚ) 0 2 ℚ)
        (scalarPow 0 2 (Empty →₀ ℚ)) := by
  refine ⟨⟨LinearEquiv.refl ℚ ℚ, fun a v => rfl, fun u v => ?_⟩, ?_⟩
  · simp [Equiv.prod_comp, mul_comm]
  · rintro ⟨e, -⟩
    have hr := e.rank_eq
    simp at hr

end FinBim

section BarCheck

variable {F : Type*} [TopologicalSpace F] {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [ChartedSpace H F]

namespace ArcMarkedSurface.Tangle

/-- A tangle with nonempty ribbon is not a bar of the empty square tangle, so `IsBar` is not
⸤always True⸥; `isBar_of_ribbon_eq_empty` gives the empty case, so it is not ⸤always False⸥
(hypothesis form on the input: no positive bigon is constructible here).
Catalogue: qt-con-from-a-boundary-m-tangle-to-its-associated-boundary-s-tangle. -/
theorem not_isBar {𝓝 : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E]
    [Fact (Module.finrank ℝ E = 2)] {B : ArcMarkedSurface 𝓝 F} {eL eR : B.Edge}
    (hB : (B.IsPuncturedPolygon 2 0 ∧ eL ≠ eR)) [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
    [SecondCountableTopology F] (o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1))
    (hS : B.IsPositive o) (h : F ≃ₜ I × I) (γ : B.Tangle) (hγ : γ.ribbon.Nonempty)
    (β : StatedSkein.SquareTangle) (hβ : range β.toFun = ∅) : ¬ γ.IsBar hB o hS h β := by
  intro hb
  have hne := (isBar_range_nonempty_iff hb).mpr hγ
  rw [hβ] at hne
  exact Set.not_nonempty_empty hne

end ArcMarkedSurface.Tangle

end BarCheck
