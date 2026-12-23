import Canon.Skein.Stated.SymplecticLeaf
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

noncomputable section

open scoped MatrixGroups DualNumber

namespace SkeinSymplecticLeafSanity

open Skein Kauffman ArcMarkedSurface Matrix.SpecialLinearGroup

/-- An element of a commutative ring as an element of its centre. -/
def centerMk {R : Type*} [CommRing R] (a : R) : Subring.center R :=
  ⟨a, Subring.mem_center_iff.2 fun g => mul_comm g a⟩

/-- The regular representation of the dual numbers `ℚ[ε]`. -/
abbrev dualReg : ℚ[ε] →ₐ[ℚ] Module.End ℚ ℚ[ε] := Algebra.lmul ℚ ℚ[ε]

/-- The regular representation of `ℚ × ℚ`. -/
abbrev prodReg : ℚ × ℚ →ₐ[ℚ] Module.End ℚ (ℚ × ℚ) := Algebra.lmul ℚ (ℚ × ℚ)

/-- The standard representation of `M₂(ℚ)` on `ℚ²`. -/
abbrev stdRep : Matrix (Fin 2) (Fin 2) ℚ →ₐ[ℚ] Module.End ℚ (Fin 2 → ℚ) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) ℚ ≃ₐ[ℚ] _).toAlgHom

/-- The scalars `ℚ · 1` as a subring of the centre of `ℚ[ε]`. -/
def dualScalars : Subring (Subring.center ℚ[ε]) :=
  ((algebraMap ℚ ℚ[ε]).codRestrict (Subring.center ℚ[ε]) fun c =>
    Subring.mem_center_iff.2 fun g => (Algebra.commutes c g).symm).range

/-- `g = [[1, 1], [-1, 0]] ∈ SL₂(ℚ)`. -/
def gTest : SL(2, ℚ) := ⟨!![1, 1; -1, 0], by simp [Matrix.det_fin_two_of]⟩

/-- `w = [[0, -1], [1, 0]] ∈ SL₂(ℚ)`. -/
def wTest : SL(2, ℚ) := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two_of]⟩

/-- `u = [[1, 1], [0, 1]] ∈ SL₂(ℚ)`. -/
def uTest : SL(2, ℚ) := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two_of]⟩

/-- A `Z`-module on which `Z` acts through the `k`-scalars, and every `k`-scalar through `Z`, is
semisimple (its `Z`-submodules are its `k`-subspaces). -/
theorem isSemisimpleModule_of_scalar {k Z V : Type*} [Field k] [Ring Z] [AddCommGroup V]
    [Module k V] [Module Z V] (h₁ : ∀ z : Z, ∃ c : k, ∀ v : V, z • v = c • v)
    (h₂ : ∀ c : k, ∃ z : Z, ∀ v : V, c • v = z • v) : IsSemisimpleModule Z V := by
  suffices ComplementedLattice (Submodule Z V) from ⟨⟩
  refine ⟨fun p => ?_⟩
  let p' : Submodule k V :=
    { carrier := p, add_mem' := p.add_mem, zero_mem' := p.zero_mem,
      smul_mem' := fun c v hv => by obtain ⟨z, hz⟩ := h₂ c; rw [hz]; exact p.smul_mem z hv }
  obtain ⟨q', hq'⟩ := Submodule.exists_isCompl p'
  let q : Submodule Z V :=
    { carrier := q', add_mem' := q'.add_mem, zero_mem' := q'.zero_mem,
      smul_mem' := fun z v hv => by obtain ⟨c, hc⟩ := h₁ z; rw [hc]; exact q'.smul_mem c hv }
  refine ⟨q, ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    exact fun v hp hq => Submodule.disjoint_def.1 hq'.disjoint v hp hq
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro v
    have hv : v ∈ p' ⊔ q' := by rw [hq'.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    exact Submodule.mem_sup.2 ⟨a, ha, b, hb, rfl⟩

/-- Semisimplicity transported along a bijective semilinear map over a surjective ring map. -/
theorem isSemisimpleModule_iff_of_smul {A B V W : Type*} [Ring A] [Ring B] [AddCommGroup V]
    [AddCommGroup W] (mA : Module A V) (mB : Module B W) (σ : A →+* B)
    (hσ : Function.Surjective σ) (e : V ≃+ W) (h : ∀ (a : A) (v : V), e (a • v) = σ a • e v) :
    IsSemisimpleModule A V ↔ IsSemisimpleModule B W := by
  have : RingHomSurjective σ := ⟨hσ⟩
  exact LinearMap.isSemisimpleModule_iff_of_bijective
    ({ toFun := e, map_add' := e.map_add, map_smul' := h } : V →ₛₗ[σ] W) e.bijective

/-- Every module structure on a zero space is semisimple. -/
theorem isSemisimpleModule_of_subsingleton {A V : Type*} [Ring A] [AddCommGroup V]
    [Subsingleton V] (m : Module A V) : IsSemisimpleModule A V :=
  (isSemisimpleModule_iff _ _).2 ⟨fun a => ⟨⊥, by
    rw [Subsingleton.elim a ⊤]
    exact isCompl_top_bot⟩⟩

/-- `ε ∈ Z(ℚ[ε])` is nilpotent and acts by a nonzero operator. -/
theorem dualReg_eps : dualReg ((centerMk ε ^ 2 : Subring.center ℚ[ε]) : ℚ[ε]) = 0 ∧
    dualReg ((centerMk ε : Subring.center ℚ[ε]) : ℚ[ε]) 1 ≠ 0 := by
  refine ⟨LinearMap.ext fun v => ?_, fun h => ?_⟩
  · simp [centerMk, pow_two, DualNumber.eps_mul_eps]
  · have := congrArg TrivSqZeroExt.snd h
    simp [centerMk] at this

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  (S : ArcMarkedSurface 𝓝 F) [FiniteDimensional ℝ E]
  [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
  [Fact (Module.finrank ℝ E = 2)]
  (o : ManifoldOrientation (𝓝.prod (modelWithCornersEuclideanHalfSpace 1))
    (F × Set.Icc (-1 : ℝ) 1))

/-- A point of `X(Σ)` as a `ℂ`-algebra map `S_{+1}(Σ) → ℂ`. -/
def charAlgHom {χ : StatedSkeinAlgebra S o ℂ 1 →ₗ[ℂ] ℂ} (hχ : χ ∈ relativeCharacterVariety S o) :
    StatedSkeinAlgebra S o ℂ 1 →ₐ[ℂ] ℂ :=
  AlgHom.ofLinearMap χ hχ.1 hχ.2

/-- Distinct characters of `Cas` have disjoint pieces `X_{(π)}(Σ)`.
Catalogue: qt-def-the-casimir-partition. -/
theorem casimirPart_disjoint {π π' : casimirSubalgebra S o →ₐ[ℂ] ℂ} (h : π ≠ π') :
    Disjoint (casimirPart S o π) (casimirPart S o π') := by
  refine Set.disjoint_left.2 fun χ h₁ h₂ => h (AlgHom.ext fun c => ?_)
  rw [← h₁.2 c, h₂.2 c]

/-- Every point of `X(Σ)` lies in the piece of its restriction to `Cas`.
Catalogue: qt-def-the-casimir-partition. -/
theorem exists_casimirPart {χ : StatedSkeinAlgebra S o ℂ 1 →ₗ[ℂ] ℂ}
    (hχ : χ ∈ relativeCharacterVariety S o) : ∃ π, χ ∈ casimirPart S o π :=
  ⟨(charAlgHom S o hχ).comp (casimirSubalgebra S o).val, hχ, fun _ => rfl⟩

/-- Every piece `X_{(π)}(Σ)` consists of characters of `S_{+1}(Σ)`.
Catalogue: qt-def-the-casimir-partition. -/
theorem casimirPart_subset (π : casimirSubalgebra S o →ₐ[ℂ] ℂ) :
    casimirPart S o π ⊆ relativeCharacterVariety S o := fun _ h => h.1

/-- With no inner punctures `Cas = ℂ · 1`, and the single piece `X_{(π)}(Σ)` is all of `X(Σ)`.
Catalogue: qt-def-the-casimir-partition. -/
theorem casimirPart_eq_of_innerPunctures_eq_empty (h : S.innerPunctures = ∅)
    (π : casimirSubalgebra S o →ₐ[ℂ] ℂ) : casimirPart S o π = relativeCharacterVariety S o := by
  refine Set.Subset.antisymm (fun _ hχ => hχ.1) fun χ hχ => ⟨hχ, fun c => ?_⟩
  have hbot : casimirSubalgebra S o = ⊥ := by
    have he : innerPunctureElements S o = ∅ := by
      ext x
      simp [innerPunctureElements, h]
    rw [casimirSubalgebra, he, Algebra.adjoin_empty]
  have hc : (c : StatedSkeinAlgebra S o ℂ 1) ∈ (⊥ : Subalgebra ℂ (StatedSkeinAlgebra S o ℂ 1)) :=
    hbot ▸ c.2
  obtain ⟨a, ha⟩ := Algebra.mem_bot.1 hc
  have hc' : c = algebraMap ℂ (casimirSubalgebra S o) a := Subtype.ext ha.symm
  rw [hc', AlgHom.commutes]
  change χ (algebraMap ℂ (StatedSkeinAlgebra S o ℂ 1) a) = algebraMap ℂ ℂ a
  rw [Algebra.algebraMap_eq_smul_one, map_smul, hχ.1, Algebra.algebraMap_eq_smul_one]

/-- Each `(g₁, g₂) ∈ D₊(SL₂)` lies in exactly one `D_{ij}`.
Catalogue: qt-def-the-bad-arcs-partition-of-d-sl2. -/
theorem existsUnique_twistedHeisenbergDoublePart {k : Type*} [Field k]
    (g : SL(2, k) × SL(2, k)) :
    ∃! ij : Fin 2 × Fin 2, g ∈ twistedHeisenbergDoublePart k ij.1 ij.2 := by
  have cell : ∀ h : SL(2, k), ∃! i : Fin 2, h ∈ ![bruhatBigCell k, bruhatSmallCell k] i := by
    intro h
    by_cases h0 : h 0 0 = 0
    · refine ⟨1, by simpa [bruhatSmallCell] using h0, fun i hi => ?_⟩
      fin_cases i
      · simp [bruhatBigCell, h0] at hi
      · rfl
    · refine ⟨0, by simpa [bruhatBigCell] using h0, fun i hi => ?_⟩
      fin_cases i
      · rfl
      · simp [bruhatSmallCell, h0] at hi
  obtain ⟨i, hi, hi'⟩ := cell (g.2⁻¹ * g.1)
  obtain ⟨j, hj, hj'⟩ := cell (g.2 * g.1⁻¹)
  exact ⟨(i, j), ⟨hi, hj⟩, fun ij h => Prod.ext (hi' _ h.1) (hj' _ h.2)⟩

/-- `(1, 1) ∈ D₀₀`: the identity lies in the big cell.
Catalogue: qt-def-the-bad-arcs-partition-of-d-sl2. -/
theorem one_mem_twistedHeisenbergDoublePart : (1, 1) ∈ twistedHeisenbergDoublePart ℚ 0 0 := by
  simp [twistedHeisenbergDoublePart, bruhatBigCell]

/-- `(g, 1) ∈ D₀₁` for `g = [[1, 1], [-1, 0]]`: `g₂⁻¹g₁ = g` is in the big cell and
`g₂g₁⁻¹ = g⁻¹ = [[0, -1], [1, 1]]` in the small one.
Catalogue: qt-def-the-bad-arcs-partition-of-d-sl2. -/
theorem gTest_mem_twistedHeisenbergDoublePart :
    (gTest, 1) ∈ twistedHeisenbergDoublePart ℚ 0 1 := by
  simp [twistedHeisenbergDoublePart, bruhatBigCell, bruhatSmallCell, gTest,
    Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two_of]

/-- `(w, u) ∈ D₀₀`: `u⁻¹w = [[-1, -1], [1, 0]]`, `uw⁻¹ = [[-1, 1], [-1, 0]]` (whereas
`wu⁻¹ = [[0, -1], [1, -1]]` is in the small cell).
Catalogue: qt-def-the-bad-arcs-partition-of-d-sl2. -/
theorem wTest_uTest_mem_twistedHeisenbergDoublePart :
    (wTest, uTest) ∈ twistedHeisenbergDoublePart ℚ 0 0 := by
  simp [twistedHeisenbergDoublePart, bruhatBigCell, wTest, uTest,
    Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two_of, Matrix.mul_apply,
    Fin.sum_univ_two]

/-- The standard representation of `M₂(ℚ)` is central (`Z(M₂(ℚ)) = ℚ · 1`).
Catalogue: qt-def-weight-module-2. -/
theorem isCentralRepresentation_stdRep : IsCentralRepresentation stdRep := by
  intro z hz
  have hz' : z ∈ Set.center (Matrix (Fin 2) (Fin 2) ℚ) := hz
  rw [Matrix.center_eq_scalar_image] at hz'
  obtain ⟨c, -, rfl⟩ := hz'
  refine ⟨c, ?_⟩
  have : Matrix.scalar (Fin 2) c = algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) c := by
    ext i j; simp [Matrix.algebraMap_matrix_apply, Matrix.diagonal_apply]
  rw [this]
  exact stdRep.commutes c

/-- The regular representation of `ℚ × ℚ` is not central: `(1, 0)` acts as a projection.
Catalogue: qt-def-weight-module-2. -/
theorem not_isCentralRepresentation_prodReg : ¬ IsCentralRepresentation prodReg := by
  intro h
  obtain ⟨c, hc⟩ := h (1, 0) (Subring.mem_center_iff.2 fun g => mul_comm g _)
  have h1 := congrArg (fun f : Module.End ℚ (ℚ × ℚ) => f (1, 0)) hc
  have h2 := congrArg (fun f : Module.End ℚ (ℚ × ℚ) => f (0, 1)) hc
  simp [Prod.ext_iff] at h1 h2
  rw [← h1] at h2
  exact zero_ne_one h2

/-- The regular representation of `ℚ` has shadow the inclusion `Z(ℚ) → ℚ`.
Catalogue: qt-def-weight-module-2. -/
theorem isShadow_lmul_self : IsShadow (Algebra.lmul ℚ ℚ) (Subring.center ℚ).subtype :=
  ⟨inferInstance, fun z => LinearMap.ext fun v => by simp [Module.algebraMap_end_apply]⟩

/-- The zero representation has no shadow.
Catalogue: qt-def-weight-module-2. -/
theorem not_isShadow_of_subsingleton {k R V : Type*} [Field k] [Ring R] [Algebra k R]
    [AddCommGroup V] [Module k V] [Subsingleton V] (r : R →ₐ[k] Module.End k V)
    (χ : Subring.center R →+* k) : ¬ IsShadow r χ :=
  fun h => not_nontrivial V h.1

/-- A representation has at most one shadow.
Catalogue: qt-def-weight-module-2. -/
theorem IsShadow.unique {k R V : Type*} [Field k] [Ring R] [Algebra k R] [AddCommGroup V]
    [Module k V] {r : R →ₐ[k] Module.End k V} {χ χ' : Subring.center R →+* k}
    (h : IsShadow r χ) (h' : IsShadow r χ') : χ = χ' := by
  have := h.1
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  ext z
  have e := congrArg (fun f : Module.End k V => f v) ((h.2 z).symm.trans (h'.2 z))
  simp only [Module.algebraMap_end_apply] at e
  have : (χ z - χ' z) • v = 0 := by rw [sub_smul, e, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right hv)

/-- A central representation is a weight representation.
Catalogue: qt-def-weight-module-2. -/
theorem isWeightRepresentation_of_isCentral {k R V : Type*} [Field k] [Ring R] [Algebra k R]
    [AddCommGroup V] [Module k V] {r : R →ₐ[k] Module.End k V} (h : IsCentralRepresentation r) :
    IsWeightRepresentation r := by
  let inst : Module (Subring.center R) V :=
    Module.compHom V ((r : R →+* Module.End k V).comp (Subring.center R).subtype)
  show IsSemisimpleModule (Subring.center R) V
  refine isSemisimpleModule_of_scalar (k := k) (fun z => ?_) (fun c => ?_)
  · obtain ⟨c, hc⟩ := h z z.2
    refine ⟨c, fun v => ?_⟩
    change r (z : R) v = c • v
    rw [hc, Module.algebraMap_end_apply]
  · refine ⟨⟨algebraMap k R c, Subring.mem_center_iff.2 fun g => (Algebra.commutes c g).symm⟩,
      fun v => ?_⟩
    change c • v = r (algebraMap k R c) v
    rw [r.commutes, Module.algebraMap_end_apply]

/-- The regular representation of `ℚ × ℚ` is a weight representation (not central).
Catalogue: qt-def-weight-module-2. -/
theorem isWeightRepresentation_prodReg : IsWeightRepresentation prodReg := by
  let inst : Module (Subring.center (ℚ × ℚ)) (ℚ × ℚ) := Module.compHom (ℚ × ℚ)
    ((prodReg : ℚ × ℚ →+* Module.End ℚ (ℚ × ℚ)).comp (Subring.center (ℚ × ℚ)).subtype)
  show IsSemisimpleModule (Subring.center (ℚ × ℚ)) (ℚ × ℚ)
  have : IsSemisimpleRing (Subring.center (ℚ × ℚ)) :=
    ((RingEquiv.subringCongr (Subring.center_eq_top (ℚ × ℚ))).trans
      Subring.topEquiv).symm.isSemisimpleRing
  infer_instance

/-- The regular representation of `ℚ[ε]` is not a weight representation: `ε` is central and
nilpotent but acts nontrivially, so the annihilator of `V` in `Z` is not radical.
Catalogue: qt-def-weight-module-2. -/
theorem not_isWeightRepresentation_dualReg : ¬ IsWeightRepresentation dualReg := by
  intro h
  let inst : Module (Subring.center ℚ[ε]) ℚ[ε] := Module.compHom ℚ[ε]
    ((dualReg : ℚ[ε] →+* Module.End ℚ ℚ[ε]).comp (Subring.center ℚ[ε]).subtype)
  have h' : IsSemisimpleModule (Subring.center ℚ[ε]) ℚ[ε] := h
  have hε : centerMk ε ∈ Module.annihilator (Subring.center ℚ[ε]) ℚ[ε] := by
    refine IsSemisimpleModule.annihilator_isRadical (M := ℚ[ε]) (Subring.center ℚ[ε]) ⟨2, ?_⟩
    rw [Module.mem_annihilator]
    intro v
    change dualReg ((centerMk ε ^ 2 : Subring.center ℚ[ε]) : ℚ[ε]) v = 0
    rw [dualReg_eps.1]; rfl
  exact dualReg_eps.2 (Module.mem_annihilator.1 hε 1)

/-- The regular representation of `ℚ[ε]` is semi-weight relative to the scalars `ℚ · 1`
(although not a weight representation).
Catalogue: qt-def-semi-weight-representation-of-a-reduced-stated-skein-algebra. -/
theorem isSemiWeightRepresentation_dualReg_scalars :
    IsSemiWeightRepresentation dualScalars dualReg := by
  let inst : Module dualScalars ℚ[ε] := Module.compHom ℚ[ε]
    ((dualReg : ℚ[ε] →+* Module.End ℚ ℚ[ε]).comp
      ((Subring.center ℚ[ε]).subtype.comp dualScalars.subtype))
  show IsSemisimpleModule dualScalars ℚ[ε]
  refine isSemisimpleModule_of_scalar (k := ℚ) (fun z => ?_) (fun c => ?_)
  · obtain ⟨c, hc⟩ := RingHom.mem_range.1 z.2
    refine ⟨c, fun v => ?_⟩
    change dualReg (((z : Subring.center ℚ[ε])) : ℚ[ε]) v = c • v
    rw [← hc]
    change algebraMap ℚ ℚ[ε] c * v = c • v
    rw [Algebra.smul_def]
  · refine ⟨⟨_, RingHom.mem_range.2 ⟨c, rfl⟩⟩, fun v => ?_⟩
    change c • v = algebraMap ℚ ℚ[ε] c * v
    rw [Algebra.smul_def]

/-- The regular representation of `ℚ[ε]` is not semi-weight relative to the whole centre.
Catalogue: qt-def-semi-weight-representation-of-a-reduced-stated-skein-algebra. -/
theorem not_isSemiWeightRepresentation_dualReg_top :
    ¬ IsSemiWeightRepresentation ⊤ dualReg := by
  intro h
  let inst : Module (⊤ : Subring (Subring.center ℚ[ε])) ℚ[ε] := Module.compHom ℚ[ε]
    ((dualReg : ℚ[ε] →+* Module.End ℚ ℚ[ε]).comp
      ((Subring.center ℚ[ε]).subtype.comp (⊤ : Subring (Subring.center ℚ[ε])).subtype))
  have h' : IsSemisimpleModule (⊤ : Subring (Subring.center ℚ[ε])) ℚ[ε] := h
  let e : (⊤ : Subring (Subring.center ℚ[ε])) := ⟨centerMk ε, trivial⟩
  have hε : e ∈ Module.annihilator (⊤ : Subring (Subring.center ℚ[ε])) ℚ[ε] := by
    refine IsSemisimpleModule.annihilator_isRadical (M := ℚ[ε]) _ ⟨2, ?_⟩
    rw [Module.mem_annihilator]
    intro v
    change dualReg ((centerMk ε ^ 2 : Subring.center ℚ[ε]) : ℚ[ε]) v = 0
    rw [dualReg_eps.1]; rfl
  exact dualReg_eps.2 (Module.mem_annihilator.1 hε 1)

/-- The zero representation is semi-weight relative to every central subring.
Catalogue: qt-def-semi-weight-representation-of-a-reduced-stated-skein-algebra. -/
theorem isSemiWeightRepresentation_of_subsingleton {k R V : Type*} [Field k] [Ring R]
    [Algebra k R] [AddCommGroup V] [Module k V] [Subsingleton V]
    (Z₀ : Subring (Subring.center R)) (r : R →ₐ[k] Module.End k V) :
    IsSemiWeightRepresentation Z₀ r :=
  isSemisimpleModule_of_subsingleton _

/-- Semi-weight relative to the whole centre `Z⁰ = Z` is weight.
Catalogue: qt-def-semi-weight-representation-of-a-reduced-stated-skein-algebra. -/
theorem isSemiWeightRepresentation_top_iff {k R V : Type*} [Field k] [Ring R] [Algebra k R]
    [AddCommGroup V] [Module k V] (r : R →ₐ[k] Module.End k V) :
    IsSemiWeightRepresentation ⊤ r ↔ IsWeightRepresentation r :=
  isSemisimpleModule_iff_of_smul _ _ (⊤ : Subring (Subring.center R)).subtype
    (fun z => ⟨⟨z, trivial⟩, rfl⟩) (AddEquiv.refl V) fun _ _ => rfl

/-- `x_r` is the middle shadow of `Canon.Skein.Stated.SemiWeight` at `Z¹ = Z⁰`:
`ker(r) ∩ Z⁰ = (ker(r) ∩ Z) ∩ Z⁰`.
Catalogue: qt-def-classical-shadow-of-an-indecomposable-semi-weight-representa. -/
theorem classicalShadow_eq_middleShadow {k R V : Type*} [Field k] [Ring R] [Algebra k R]
    [AddCommGroup V] [Module k V] (Z₀ : Subring (Subring.center R))
    (r : R →ₐ[k] Module.End k V) : classicalShadow Z₀ r = middleShadow Z₀ r :=
  rfl

/-- The zero representation has classical shadow the unit ideal.
Catalogue: qt-def-classical-shadow-of-an-indecomposable-semi-weight-representa. -/
theorem classicalShadow_eq_top_of_subsingleton {k R V : Type*} [Field k] [Ring R] [Algebra k R]
    [AddCommGroup V] [Module k V] [Subsingleton V] (Z₀ : Subring (Subring.center R))
    (r : R →ₐ[k] Module.End k V) : classicalShadow Z₀ r = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  change r (((1 : Z₀) : Subring.center R) : R) = 0
  exact LinearMap.ext fun v => Subsingleton.elim _ _

/-- For a representation with shadow `χ`, `x_r = ker(χ|_{Z⁰})`.
Catalogue: qt-def-classical-shadow-of-an-indecomposable-semi-weight-representa. -/
theorem classicalShadow_eq_ker_of_isShadow {k R V : Type*} [Field k] [Ring R] [Algebra k R]
    [AddCommGroup V] [Module k V] {r : R →ₐ[k] Module.End k V} {χ : Subring.center R →+* k}
    (h : IsShadow r χ) (Z₀ : Subring (Subring.center R)) :
    classicalShadow Z₀ r = RingHom.ker (χ.comp Z₀.subtype) := by
  have := h.1
  ext z
  change r ((z : Subring.center R) : R) = 0 ↔ χ (z : Subring.center R) = 0
  rw [h.2 z, map_eq_zero_iff _ (algebraMap k (Module.End k V)).injective]

end SkeinSymplecticLeafSanity
