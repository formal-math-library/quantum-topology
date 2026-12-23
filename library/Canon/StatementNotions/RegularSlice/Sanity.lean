import Canon.AlgebraicGeometry.Group.Reductive.AdjointQuotient.Kostant
import Canon.ClassicalLanglands.AdjointRepresentation
import Canon.Geometry.Manifold.Symplectic.CoadjointOrbit
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.KostantSlice
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SlTwoLie
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SpecialLinearAdjoint
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.PrincipalTriple
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SpecialLinearPoints
import Canon.Lemmas.Hamiltonian.TwoPointsTheory
import Canon.Lemmas.StatementNotions.RegularSlice.Kostant
import Canon.StatementNotions.RegularSlice

/-!
# Tests for the slices of the regular coadjoint orbits

* Orbits, their tangent spaces and regular forms are those of the coadjoint representation.
* The slices of Kostant are slices, for `SL₃` that of the matrices `(0 1 0; p 0 1; q p 0)`.  For
  `SL₂` neither the diagonal matrices nor all matrices form one.
* The isotropy algebras on a slice have at most its dimension; for `SL₃` they are commutative.
* For a torus and for a finite group the only slice is the whole space.
* The coadjoint action carries slices to slices.
-/

noncomputable section

open HopfAlgebra ComplexAlgebraicGroup WithConv

namespace StatementNotions.RegularSliceSanity

variable {G : ComplexAlgebraicGroup}

section Orbits

/-- A form lies on its orbit. -/
theorem mem_coadjointOrbit_self (ν : Module.Dual ℂ G.LieAlg) : ν ∈ coadjointOrbit ν :=
  ⟨(1 : WithConv G.Point).ofConv,
    congrArg (ν ∘ₗ ·) (map_one (lieAdjointRepresentation ℂ G.functions))⟩

/-- The coadjoint orbit is that of the adjoint representation. -/
theorem coadjointOrbit_eq (ν : Module.Dual ℂ G.LieAlg) :
    coadjointOrbit ν =
      LieAlgebra.coadjointOrbitOfRep (lieAdjointRepresentation ℂ G.functions) ν := by
  ext μ
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨(toConv g)⁻¹, congrArg (fun h ↦ ν ∘ₗ lieAdjointRepresentation ℂ G.functions h)
      (inv_inv (toConv g))⟩
  · rintro ⟨g, rfl⟩
    exact ⟨g⁻¹.ofConv, rfl⟩

/-- The tangent space of the orbit consists of the forms `⁅ξ, ν⁆`. -/
theorem mem_orbitTangent_iff {ν μ : Module.Dual ℂ G.LieAlg} :
    μ ∈ orbitTangent ν ↔ ∃ ξ : G.LieAlg, ⁅ξ, ν⁆ = μ := by
  constructor
  · rintro ⟨ξ, rfl⟩
    refine ⟨-ξ, LinearMap.ext fun η ↦ ?_⟩
    simp
  · rintro ⟨ξ, rfl⟩
    refine ⟨-ξ, LinearMap.ext fun η ↦ ?_⟩
    simp

/-- The orbit has the dimension of the Lie algebra less that of the stabiliser. -/
theorem finrank_orbitTangent_add_finrank_stabilizer (ν : Module.Dual ℂ G.LieAlg) :
    Module.finrank ℂ (orbitTangent ν) +
      Module.finrank ℂ (LieAlgebra.coadjointLieStabilizer ν) = Module.finrank ℂ G.LieAlg := by
  let T := (LieAlgebra.ad ℂ G.LieAlg : G.LieAlg →ₗ[ℂ] Module.End ℂ G.LieAlg).compr₂ ν
  have h : (LieAlgebra.coadjointLieStabilizer ν).toSubmodule = LinearMap.ker T := by
    ext ξ
    show ⁅ξ, ν⁆ = 0 ↔ T ξ = 0
    rw [← neg_eq_zero]
    exact Eq.congr_left (LinearMap.ext fun η ↦ by simp [T])
  exact (congrArg (fun V : Submodule ℂ G.LieAlg ↦ _ + Module.finrank ℂ V) h).trans
    T.finrank_range_add_finrank_ker

/-- Regular forms are the regular complex points of the dual of the Lie algebra. -/
theorem isRegularForm_iff_isCoadjointRegular (ν : Module.Dual ℂ G.LieAlg) :
    IsRegularForm ν ↔ LieAlgebra.IsCoadjointRegular ℂ G.LieAlg (SymmetricAlgebra.lift ν) := by
  have h (μ : Module.Dual ℂ G.LieAlg) : Module.finrank ℂ (orbitTangent μ) + Module.finrank ℂ
      (LieAlgebra.coadjointKernel ℂ G.LieAlg (SymmetricAlgebra.lift μ)).toSubmodule =
        Module.finrank ℂ G.LieAlg := by
    let T := LinearMap.liftBaseChange ℂ (LinearMap.llcomp ℂ G.LieAlg G.LieAlg ℂ
      ((SymmetricAlgebra.lift μ).toLinearMap ∘ₗ SymmetricAlgebra.ι ℂ G.LieAlg) ∘ₗ
        (LieAlgebra.ad ℂ G.LieAlg : G.LieAlg →ₗ[ℂ] Module.End ℂ G.LieAlg))
    have hT : orbitTangent μ = LinearMap.range T := by
      rw [LinearMap.range_liftBaseChange]
      refine (Submodule.span_eq _).symm.trans (congrArg _ (Set.ext fun η ↦ exists_congr fun ξ ↦
        Eq.congr_left (LinearMap.ext fun ζ ↦ ?_)))
      exact (SymmetricAlgebra.lift_ι_apply μ ⁅ξ, ζ⁆).symm
    refine Eq.trans ?_ (T.finrank_range_add_finrank_ker.trans Module.finrank_baseChange)
    rw [hT]
    rfl
  refine ⟨fun hν η ↦ ?_, fun hν μ ↦ ?_⟩
  · obtain ⟨μ, rfl⟩ := SymmetricAlgebra.lift.surjective η
    have := hν μ
    have := h μ
    have := h ν
    omega
  · have := hν (SymmetricAlgebra.lift μ)
    have := h μ
    have := h ν
    omega

/-- A slice, told by the coadjoint representation: its regular points, its orbits and the forms
`⁅ξ, σ⁆` tangent to them. -/
theorem isRegularSlice_iff {S : AffineSubspace ℂ (Module.Dual ℂ G.LieAlg)} :
    IsRegularSlice S ↔ ∀ ν : Module.Dual ℂ G.LieAlg,
      LieAlgebra.IsCoadjointRegular ℂ G.LieAlg (SymmetricAlgebra.lift ν) →
      ∃ σ, (S : Set (Module.Dual ℂ G.LieAlg)) ∩ LieAlgebra.coadjointOrbitOfRep
          (lieAdjointRepresentation ℂ G.functions) ν = {σ} ∧
        ∀ μ, ∃ δ ∈ S.direction, ∃ ξ : G.LieAlg, δ + ⁅ξ, σ⁆ = μ := by
  refine forall_congr' fun ν ↦ imp_congr (isRegularForm_iff_isCoadjointRegular ν) ?_
  rw [coadjointOrbit_eq]
  refine exists_congr fun σ ↦ and_congr_right fun _ ↦
    Submodule.codisjoint_iff_exists_add_eq.trans ?_
  refine forall_congr' fun μ ↦ exists_congr fun δ ↦ ?_
  simp only [mem_orbitTangent_iff]
  constructor
  · rintro ⟨_, hδ, ⟨ξ, rfl⟩, h⟩
    exact ⟨hδ, ξ, h⟩
  · rintro ⟨hδ, ξ, h⟩
    exact ⟨_, hδ, ⟨ξ, rfl⟩, h⟩

/-- The isotropy algebra of a regular form on a slice has at most the dimension of the slice. -/
theorem finrank_coadjointLieStabilizer_le {S : AffineSubspace ℂ (Module.Dual ℂ G.LieAlg)}
    (hS : IsRegularSlice S) {σ : Module.Dual ℂ G.LieAlg} (hσ : σ ∈ S) (h : IsRegularForm σ) :
    Module.finrank ℂ (LieAlgebra.coadjointLieStabilizer σ) ≤ Module.finrank ℂ S.direction := by
  obtain ⟨τ, hτ, hc⟩ := hS σ h
  obtain rfl : σ = τ := hτ.subset ⟨hσ, mem_coadjointOrbit_self σ⟩
  have h1 := finrank_orbitTangent_add_finrank_stabilizer σ
  have h2 := Submodule.finrank_add_le_finrank_add_finrank S.direction (orbitTangent σ)
  rw [hc.eq_top, finrank_top, Subspace.dual_finrank_eq] at h2
  omega

end Orbits

section Examples

/-- The slices of Kostant are affine subspaces and slices of the regular orbits. -/
theorem exists_isRegularSlice_of_isKostantSlice [ConnectedSpace (PrimeSpectrum G.functions)]
    {K : Set (Module.Dual ℂ G.LieAlg)} (hK : IsKostantSlice K) :
    ∃ S : AffineSubspace ℂ (Module.Dual ℂ G.LieAlg),
      (S : Set (Module.Dual ℂ G.LieAlg)) = K ∧ IsRegularSlice S := by
  obtain ⟨_, e, h, f, hehf, rfl⟩ := id hK
  let S : AffineSubspace ℂ (Module.Dual ℂ G.LieAlg) :=
    { carrier := kostantSlice hehf
      smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ h₁ h₂ h₃ ↦ by
        rw [GarsideBaxter.MooreTachikawa.mem_kostantSlice_iff] at h₁ h₂ h₃ ⊢
        obtain ⟨⟨v₁, hv₁, rfl⟩, ⟨v₂, hv₂, rfl⟩, v₃, hv₃, rfl⟩ := And.intro h₁ (And.intro h₂ h₃)
        refine ⟨c • (v₁ - v₂) + v₃, by simp [hv₁, hv₂, hv₃], ?_⟩
        rw [vsub_eq_sub, vadd_eq_add, ← map_sub, ← map_smul, ← map_add]
        exact congrArg _ (by abel_nf) }
  exact ⟨S, rfl, isRegularSlice_of_isKostantSlice hK⟩

/-- The matrices `(0 1 0; p 0 1; q p 0)` form a slice for `SL₃`. -/
theorem exists_isRegularSlice_specialLinear_three :
    ∃ S : AffineSubspace ℂ (Module.Dual ℂ (specialLinear 3).LieAlg),
      (S : Set (Module.Dual ℂ (specialLinear 3).LieAlg)) =
        Set.range (fun p : ℂ × ℂ ↦ traceDual !![0, 1, 0; p.1, 0, 1; p.2, p.1, 0]) ∧
      IsRegularSlice S :=
  have := GarsideBaxter.MooreTachikawa.SlThree.connectedSpace_primeSpectrum
  exists_isRegularSlice_of_isKostantSlice isKostantSlice_specialLinear_three

open SlThree in
/-- The isotropy algebra of a trace form consists of the matrices that commute with its matrix. -/
theorem mem_coadjointLieStabilizer_traceDual {A : Matrix (Fin 3) (Fin 3) ℂ} {ξ : Lie} :
    ξ ∈ LieAlgebra.coadjointLieStabilizer (traceDual A) ↔ Commute A (mat ξ) := by
  have key (η : Lie) : (traceDual A) ⁅ξ, η⁆ = ((A * mat ξ - mat ξ * A) * mat η).trace := by
    refine (congrArg (fun M ↦ (A * M).trace) (mat_lie ξ η)).trans ?_
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_sub, ← mul_assoc,
      Matrix.trace_mul_comm A, mul_assoc, mul_assoc, Matrix.trace_mul_comm (mat η)]
  have h0 : ξ ∈ LieAlgebra.coadjointLieStabilizer (traceDual A) ↔
      ∀ η, (traceDual A) ⁅ξ, η⁆ = 0 := by
    refine (LinearMap.ext_iff (f := ⁅ξ, traceDual A⁆) (g := 0)).trans (forall_congr' fun η ↦ ?_)
    simp
  rw [h0, Commute, SemiconjBy, ← sub_eq_zero]
  refine ⟨fun h ↦ (Matrix.ext_iff_trace_mul_right (R := ℂ)).2 fun Y ↦ ?_, fun h η ↦ by
    rw [key, h, Matrix.zero_mul, Matrix.trace_zero]⟩
  obtain ⟨η, hη⟩ : ∃ η : Lie, mat η = Y - (Y.trace / 3) • 1 :=
    SpecialLinearFunctions.exists_tangent (by simp)
  have := h η
  rw [key, hη, Matrix.mul_sub, Matrix.trace_sub, mul_smul_comm, mul_one, Matrix.trace_smul,
    Matrix.trace_sub (A * _), Matrix.trace_mul_comm A, sub_self, smul_zero, sub_zero] at this
  rw [this, Matrix.zero_mul, Matrix.trace_zero]

open SlThree in
/-- For `SL₃` the isotropy algebras of the points of a slice are commutative, and their dimension is
two, the rank of the group. -/
theorem exists_isRegularSlice_isotropy :
    ∃ S : AffineSubspace ℂ (Module.Dual ℂ Lie), IsRegularSlice S ∧
      ∀ σ ∈ S, Module.finrank ℂ (LieAlgebra.coadjointLieStabilizer σ) = 2 ∧
        ∀ ξ ∈ LieAlgebra.coadjointLieStabilizer σ, ∀ η ∈ LieAlgebra.coadjointLieStabilizer σ,
          ⁅ξ, η⁆ = 0 := by
  obtain ⟨S, hS, h⟩ := exists_isRegularSlice_specialLinear_three
  refine ⟨S, h, fun σ hσ ↦ ?_⟩
  obtain ⟨⟨p, q⟩, rfl⟩ := hS.subset hσ
  dsimp only
  set A : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; p, 0, 1; q, p, 0] with hA
  let L := LieAlgebra.coadjointLieStabilizer (traceDual A)
  have hL {ξ : Lie} : ξ ∈ L ↔ Commute A (mat ξ) := mem_coadjointLieStabilizer_traceDual
  have hX {ξ : Lie} (hξ : ξ ∈ L) :
      mat ξ = mat ξ 0 0 • 1 + mat ξ 0 1 • A + mat ξ 0 2 • (A * A - p • 1) := by
    have h := hL.1 hξ
    generalize mat ξ = X at h
    have e (i j : Fin 3) := congrFun₂ h.eq i j
    have e00 := e 0 0
    have e01 := e 0 1
    have e02 := e 0 2
    have e10 := e 1 0
    have e11 := e 1 1
    have e12 := e 1 2
    simp [hA, Matrix.mul_apply, Fin.sum_univ_three] at e00 e01 e02 e10 e11 e12
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hA]
    exacts [e00, e01, e02, by linear_combination e10 + p * e01 + q * e02,
      by linear_combination e11 + e00 + p * e02, by linear_combination e12 + e01]
  constructor
  · let f : L →ₗ[ℂ] ℂ × ℂ :=
      { toFun := fun ξ ↦ (mat ξ.1 0 1, mat ξ.1 0 2)
        map_add' := fun ξ η ↦ by simp
        map_smul' := fun c ξ ↦ by simp }
    refine (LinearEquiv.ofBijective f ⟨(injective_iff_map_eq_zero f).2 fun ξ hξ ↦ ?_,
      fun ⟨a, b⟩ ↦ ?_⟩).finrank_eq.trans (by simp)
    · have h1 := hX ξ.2
      rw [show mat ξ.1 0 1 = 0 from congrArg Prod.fst hξ,
        show mat ξ.1 0 2 = 0 from congrArg Prod.snd hξ, zero_smul, zero_smul, add_zero,
        add_zero] at h1
      have h2 := trace_mat ξ.1
      rw [h1] at h2
      simp at h2
      refine Subtype.ext (mat_injective ?_)
      rw [h1, show mat ξ.1 0 0 = 0 by linear_combination h2 / 3, zero_smul]
      exact (map_zero mat).symm
    · obtain ⟨ξ, hξ⟩ : ∃ ξ : Lie, mat ξ = a • A + b • (A * A - (4 * p / 3) • 1) :=
        SpecialLinearFunctions.exists_tangent (by
          simp [hA, Matrix.trace_fin_three]
          exact Or.inr (by ring))
      refine ⟨⟨ξ, hL.2 ?_⟩, ?_⟩
      · rw [hξ]
        exact ((Commute.refl A).smul_right a).add_right
          ((((Commute.refl A).mul_right (Commute.refl A)).sub_right
            ((Commute.one_right A).smul_right _)).smul_right b)
      · show (mat ξ 0 1, mat ξ 0 2) = (a, b)
        rw [hξ]
        simp [hA]
  · intro ξ hξ η hη
    refine mat_injective ((mat_lie ξ η).trans ?_)
    rw [map_zero, sub_eq_zero, hX hη]
    have h := (hL.1 hξ).symm
    exact (((Commute.one_right _).smul_right _).add_right (h.smul_right _)).add_right
      (((h.mul_right h).sub_right ((Commute.one_right _).smul_right _)).smul_right _)

open FurtherTheory.GinzburgKazhdan SlTwo in
/-- For `SL₂` the trace form of the diagonal matrix `(1, -1)` is regular. -/
theorem isRegularForm_diagonal : IsRegularForm (traceDual !![1, 0; 0, -1]) := by
  have : LieAlgebra.IsSemisimple ℂ (specialLinear 2).LieAlg := SpecialLinearLie.isSemisimple 2
  intro μ
  let ν : Module.Dual ℂ (specialLinear 2).LieAlg := traceDual !![1, 0; 0, -1]
  have hν : killingVector ν = (4 : ℂ)⁻¹ • tangentH := by
    refine killingVector.symm.injective (LinearMap.ext fun η ↦ ?_)
    refine (killingForm_killingVector ν η).trans ?_
    refine Eq.trans ?_ (killingForm_apply ((4 : ℂ)⁻¹ • tangentH) η).symm
    rw [map_smul, mat_h, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul,
      mul_inv_cancel_left₀ (by norm_num)]
    rfl
  have h1 : Module.finrank ℂ (LinearMap.ker (LieAlgebra.ad ℂ (specialLinear 2).LieAlg
      (killingVector ν))) ≤ 1 := by
    refine (Submodule.finrank_mono fun v hv ↦ ?_).trans_eq
      (finrank_span_singleton isSl2Triple.h_ne_zero)
    have hv0 : ⁅tangentH, v⁆ = 0 := by
      have := LinearMap.mem_ker.1 hv
      rw [hν, LieAlgebra.ad_apply, smul_lie] at this
      exact (smul_eq_zero.1 this).resolve_left (by norm_num)
    have h := congrArg mat hv0
    rw [mat_lie, mat_h, mat_eta v, map_zero] at h
    have h01 := congrFun₂ h 0 1
    have h10 := congrFun₂ h 1 0
    simp at h01 h10
    refine Submodule.mem_span_singleton.2 ⟨mat v 0 0, ?_⟩
    conv_rhs => rw [eq_combination v]
    simp [h01, show mat v 1 0 = 0 by linear_combination -h10 / 2]
  have h2 : 1 ≤ Module.finrank ℂ (LinearMap.ker (LieAlgebra.ad ℂ (specialLinear 2).LieAlg
      (killingVector μ))) := by
    refine Submodule.one_le_finrank_iff.2 fun hbot ↦ ?_
    have hμ : killingVector μ = 0 :=
      (Submodule.mem_bot ℂ).1 (hbot ▸ LinearMap.mem_ker.2 (lie_self (killingVector μ)))
    refine isSl2Triple.h_ne_zero ((Submodule.mem_bot ℂ).1 (hbot ▸ LinearMap.mem_ker.2 ?_))
    rw [hμ, map_zero, LinearMap.zero_apply]
  have h3 := finrank_orbitTangent_add μ
  have h4 := finrank_orbitTangent_add ν
  show Module.finrank ℂ (orbitTangent μ) ≤ Module.finrank ℂ (orbitTangent ν)
  omega

/-- For `SL₂` no slice has both the diagonal matrices `(1, -1)` and `(-1, 1)`, which are
conjugate. -/
theorem not_isRegularSlice_of_mem {S : AffineSubspace ℂ (Module.Dual ℂ (specialLinear 2).LieAlg)}
    (h : traceDual !![1, 0; 0, -1] ∈ S) (h' : traceDual !![-1, 0; 0, 1] ∈ S) :
    ¬ IsRegularSlice S := by
  intro hS
  obtain ⟨σ, hσ, -⟩ := hS _ isRegularForm_diagonal
  let N : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
  have hN : N.det = 1 := by simp [N, Matrix.det_fin_two]
  let g : (specialLinear 2).Point := SpecialLinearFunctions.lift N hN
  have hg : traceDual !![1, 0; 0, -1] ∘ₗ PointDerivation.adjoint g = traceDual !![-1, 0; 0, 1] := by
    refine LinearMap.ext fun ξ ↦ ?_
    have h1 : SlTwo.mat (PointDerivation.adjoint g ξ) = N * SlTwo.mat ξ * N.adjugate :=
      (SpecialLinearFunctions.tangentMatrix_adjoint_point g ξ).trans
        (congrArg (fun M ↦ M * SlTwo.mat ξ * M.adjugate)
          (GarsideBaxter.MooreTachikawa.pointMatrix_lift N hN))
    refine (congrArg (fun M ↦ (!![1, 0; 0, -1] * M).trace) h1).trans ?_
    refine Eq.trans ?_ (congrArg (fun M ↦ (!![-1, 0; 0, 1] * M).trace) (SlTwo.mat_eta ξ)).symm
    rw [SlTwo.mat_eta ξ, Matrix.adjugate_fin_two]
    simp [N, Matrix.trace_fin_two]
  have h1 : traceDual !![1, 0; 0, -1] = σ := hσ.subset ⟨h, mem_coadjointOrbit_self _⟩
  have h2 : traceDual !![-1, 0; 0, 1] = σ := hσ.subset ⟨h', g, hg⟩
  have h3 := LinearMap.congr_fun (h1.trans h2.symm) SlTwo.tangentH
  have h4 : (!![1, 0; 0, -1] * SlTwo.mat SlTwo.tangentH).trace =
      (!![-1, 0; 0, 1] * SlTwo.mat SlTwo.tangentH).trace := h3
  rw [SlTwo.mat_h] at h4
  norm_num [Matrix.trace_fin_two] at h4

/-- So the whole space is no slice for `SL₂`. -/
theorem not_isRegularSlice_top :
    ¬ IsRegularSlice (⊤ : AffineSubspace ℂ (Module.Dual ℂ (specialLinear 2).LieAlg)) :=
  not_isRegularSlice_of_mem trivial trivial

end Examples

section Action

variable {S : AffineSubspace ℂ (Module.Dual ℂ G.LieAlg)}

/-- The action of a point of the group on linear forms. -/
def coadjoint (g : G.Point) : Module.Dual ℂ G.LieAlg →ₗ[ℂ] Module.Dual ℂ G.LieAlg :=
  LinearMap.lcomp ℂ ℂ (PointDerivation.adjoint g)

/-- The coadjoint action carries slices to slices. -/
theorem isRegularSlice_map (hS : IsRegularSlice S) (g : G.Point) :
    IsRegularSlice (S.map (coadjoint g).toAffineMap) := by
  have := smooth_of_charZero (k := ℂ) (H := G.functions)
  let ρ := lieAdjointRepresentation ℂ G.functions
  have horb (ν μ : Module.Dual ℂ G.LieAlg) :
      coadjoint g μ ∈ coadjointOrbit ν ↔ μ ∈ coadjointOrbit ν := by
    constructor
    · rintro ⟨h, hh⟩
      refine ⟨(toConv h * (toConv g)⁻¹).ofConv, LinearMap.ext fun x ↦ ?_⟩
      have h1 := LinearMap.congr_fun hh (ρ (toConv g)⁻¹ x)
      refine (congrArg ν (LinearMap.congr_fun (map_mul ρ (toConv h) (toConv g)⁻¹) x)).trans
        (h1.trans (congrArg μ (ρ.self_inv_apply (toConv g) x)))
    · rintro ⟨h, rfl⟩
      exact ⟨(toConv h * toConv g).ofConv, LinearMap.ext fun x ↦
        congrArg ν (LinearMap.congr_fun (map_mul ρ (toConv h) (toConv g)) x)⟩
  intro ν hν
  obtain ⟨σ, hσ, hcod⟩ := hS ν hν
  obtain ⟨hσS, hσν⟩ := hσ.superset rfl
  refine ⟨coadjoint g σ, Set.eq_singleton_iff_unique_mem.2
    ⟨⟨⟨σ, hσS, rfl⟩, (horb ν σ).2 hσν⟩, ?_⟩, ?_⟩
  · rintro _ ⟨⟨μ, hμ, rfl⟩, h⟩
    exact congrArg (coadjoint g) (hσ.subset ⟨hμ, (horb ν μ).1 h⟩)
  · rw [Submodule.codisjoint_iff_exists_add_eq] at hcod ⊢
    intro η
    obtain ⟨a, b, ha, ⟨ξ, rfl⟩, hab⟩ := hcod (coadjoint (pointInv g) η)
    refine ⟨coadjoint g a, _, ?_, ⟨PointDerivation.adjoint (pointInv g) ξ, rfl⟩,
      LinearMap.ext fun x ↦ ?_⟩
    · rw [AffineSubspace.map_direction]
      exact ⟨a, ha, rfl⟩
    · have h1 := LinearMap.congr_fun hab (PointDerivation.adjoint g x)
      refine Eq.trans ?_ (h1.trans (congrArg η (ρ.inv_self_apply (toConv g) x)))
      refine congrArg (a (PointDerivation.adjoint g x) + σ ·) ?_
      refine (adjoint_lie g _ x).trans (congrArg (⁅·, _⁆) ?_)
      exact ρ.self_inv_apply (toConv g) ξ

end Action

section Commutative

variable {S : AffineSubspace ℂ (Module.Dual ℂ G.LieAlg)}

/-- If the coadjoint orbits are points, the only slice is the whole space. -/
theorem isRegularSlice_iff_eq_top (hG : ∀ (g : G.Point) ξ, PointDerivation.adjoint g ξ = ξ)
    (hL : ∀ ξ η : G.LieAlg, ⁅ξ, η⁆ = 0) : IsRegularSlice S ↔ S = ⊤ := by
  have horb (ν : Module.Dual ℂ G.LieAlg) : coadjointOrbit ν = {ν} :=
    Set.eq_singleton_iff_unique_mem.2 ⟨mem_coadjointOrbit_self ν, by
      rintro _ ⟨g, rfl⟩
      exact LinearMap.ext fun ξ ↦ congrArg ν (hG g ξ)⟩
  have htan (ν : Module.Dual ℂ G.LieAlg) : orbitTangent ν = ⊥ :=
    LinearMap.range_eq_bot.2 (LinearMap.ext₂ fun ξ η ↦ by simp [hL])
  constructor
  · refine fun h ↦ eq_top_iff.2 fun ν _ ↦ ?_
    obtain ⟨σ, hσ, -⟩ := h ν fun μ ↦ by rw [htan, htan]
    obtain ⟨hS, hσν⟩ := hσ.superset rfl
    rw [horb] at hσν
    exact hσν ▸ hS
  · rintro rfl ν -
    exact ⟨ν, by rw [horb, AffineSubspace.top_coe, Set.univ_inter],
      by rw [AffineSubspace.direction_top]; exact codisjoint_top_left⟩

/-- For the torus `𝔾_m` the only slice is the whole space. -/
theorem isRegularSlice_multiplicativeGroup_iff
    {S : AffineSubspace ℂ (Module.Dual ℂ HamiltonianWitness.multiplicativeGroup.LieAlg)} :
    IsRegularSlice S ↔ S = ⊤ :=
  isRegularSlice_iff_eq_top HamiltonianWitness.adjoint_eq fun ξ η ↦
    HamiltonianWitness.tangent_ext (by
      rw [map_zero, LinearMap.zero_apply, PointDerivation.toForm_lie, LinearMap.convMul_apply,
        LinearMap.convMul_apply, HamiltonianWitness.comul_character]
      simp [mul_comm])

/-- For a group of two elements the only slice is the point that is the whole space. -/
theorem isRegularSlice_two_iff
    {S : AffineSubspace ℂ (Module.Dual ℂ HamiltonianWitness.two.LieAlg)} :
    IsRegularSlice S ↔ S = ⊤ :=
  isRegularSlice_iff_eq_top (fun _ _ ↦ Subsingleton.elim _ _) fun _ _ ↦ Subsingleton.elim _ _

end Commutative

end StatementNotions.RegularSliceSanity

end
