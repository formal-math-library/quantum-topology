import Canon.AlgebraicGeometry.Hamiltonian.Slice.Sanity
import Canon.AlgebraicGeometry.Hamiltonian.Variety.Sanity
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SmoothPoints
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Smooth
import Canon.Lemmas.FurtherProofs.CurveTorsor.FixedSection
import Canon.Lemmas.StatementNotions.SliceTransport.RegularSlice
import Canon.Lemmas.StatementNotions.TrivialGroup
import Canon.StatementNotions.RegularSlice.Sanity
import Canon.StatementNotions.SymplecticSubvariety

/-!
# Tests for the symplectic subvarieties of `T*G`

They are smooth holomorphic symplectic varieties, determined by their points up to isomorphism and
stable under left translations.  For a Kostant slice `S` the variety `G × S` is the bundle of the
slice, and there is one for every affine slice of the regular coadjoint orbits.  The whole of `T*G`
is a symplectic subvariety; the zero section and the fibres are not.
-/

noncomputable section

namespace SymplecticSubvarietySanity

open HopfAlgebra ComplexAlgebraicGroup HamiltonianAlgebra StatementNotions WithConv
open FurtherTheory.GinzburgKazhdan GarsideBaxter.MooreTachikawa
open scoped TensorProduct

variable {G : ComplexAlgebraicGroup} {S S' : AffineSubspace ℂ (Module.Dual ℂ G.LieAlg)}
  {Z : HamiltonianAlgebra fun _ : Unit ↦ G}

/-- For a Kostant slice the variety `G × S` is the bundle of the slice. -/
theorem isSliceBundle_iff_exists :
    IsSliceBundle (S : Set (Module.Dual ℂ G.LieAlg)) Z ↔
      IsKostantSlice (S : Set (Module.Dual ℂ G.LieAlg)) ∧ ∃ X : SymplecticSubvariety G,
        X.points = Set.univ ×ˢ (S : Set (Module.Dual ℂ G.LieAlg)) ∧ X.functions = Z := by
  rw [StatementNotions.isSliceBundle_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ h.exists_symplecticSubvariety (exists_prod_eq S), ?_⟩
  rintro ⟨X, hX, rfl⟩
  exact hX ▸ X.isCotangentRestriction

/-- The points determine the Hamiltonian algebra of functions. -/
theorem isomorphic_of_points_eq {X X' : SymplecticSubvariety G} (h : X.points = X'.points) :
    X.functions.Isomorphic X'.functions :=
  X.isCotangentRestriction.isomorphic (h ▸ X'.isCotangentRestriction)

/-- The restriction maps onto the functions on the subvariety. -/
theorem surjective_restrict (X : SymplecticSubvariety G) : Function.Surjective X.restrict :=
  fun f ↦ (X.exists_extension f).imp fun _ h ↦ h.1

theorem finiteType (X : SymplecticSubvariety G) : Algebra.FiniteType ℂ X.functions.carrier :=
  have := finiteType_cotangentFunctions G
  .of_surjective (X.restrict.comp X.trivialization.toAlgHom)
    ((surjective_restrict X).comp X.trivialization.surjective)

/-- The restricted form is nondegenerate at every point. -/
theorem isNondegenerateAt (X : SymplecticSubvariety G) (m : Ideal X.functions.carrier)
    [m.IsMaximal] : X.functions.poisson.IsNondegenerateAt m := by
  have := smooth_of_charZero (k := ℂ) (H := G.functions)
  have : IsReduced G.functions := isReduced_of_charZero (k := ℂ)
  let P := MvPolynomial (Fin (Module.finrank ℂ G.LieAlg)) ℂ
  have : Algebra.Smooth ℂ P := ⟨inferInstance, inferInstance⟩
  have : Algebra.Smooth ℂ (G.functions ⊗[ℂ] P) := .comp ℂ G.functions _
  have : Algebra.Smooth ℂ X.cotangent.carrier := .of_equiv ((Algebra.TensorProduct.congr
    AlgEquiv.refl (SymmetricAlgebra.equivMvPolynomial (Module.finBasis ℂ G.LieAlg)).symm).trans
      X.trivialization)
  have := (Algebra.smooth_iff_isRegularRing ℂ X.cotangent.carrier).1 inferInstance
  have hX := surjective_restrict X
  have := Ideal.comap_isMaximal_of_surjective X.restrict hX (K := m)
  intro f hf h
  obtain ⟨a, rfl, ha⟩ := X.exists_extension f
  have h1 := (HamiltonianVarietySanity.isHolomorphicSymplecticVariety_cotangent G X.cotangent
    ⟨_, X.isCotangentTrivialization⟩).nondegenerate (m.comap X.restrict) inferInstance a hf
      fun b ↦ by rw [Ideal.mem_comap, ha]; exact h _
  have h2 := Ideal.mem_map_of_mem X.restrict h1
  rwa [Ideal.map_pow, Ideal.map_comap_of_surjective _ hX] at h2

/-- Symplectic subvarieties are smooth. -/
theorem smooth (X : SymplecticSubvariety G) : Algebra.Smooth ℂ X.functions.carrier :=
  have := finiteType X
  PoissonAlgebra.smooth_of_isNondegenerateAt fun m _ ↦ isNondegenerateAt X m

/-- The restricted form is symplectic. -/
theorem isHolomorphicSymplecticVariety (X : SymplecticSubvariety G) :
    X.functions.poisson.IsHolomorphicSymplecticVariety := by
  refine ⟨finiteType X, ⟨fun z ⟨n, hz⟩ ↦ ?_⟩, fun m _ _ ↦ isNondegenerateAt X m⟩
  obtain ⟨a, rfl⟩ := surjective_restrict X z
  obtain ⟨x, rfl⟩ := X.trivialization.surjective a
  rw [← map_pow, ← map_pow, X.restrict_eq_zero_iff] at hz
  exact (X.restrict_eq_zero_iff x).2 fun y hy ↦
    eq_zero_of_pow_eq_zero ((map_pow _ x n).symm.trans (hz y hy))

/-- The whole of `T*G` is a symplectic subvariety. -/
theorem exists_points_eq_univ
    {T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) (fun _ : Unit ↦ G))}
    {e : G.CotangentFunctions ≃ₐ[ℂ] T.carrier} (hT : T.IsCotangentTrivialization e) :
    ∃ X : SymplecticSubvariety G, X.points = Set.univ ∧ X.functions =
      { carrier := T.carrier
        poisson := T.poisson
        action := fun _ : Unit ↦ T.action (.inl ())
        act_comm := fun i j h ↦ absurd (Subsingleton.elim i j) h
        act_comoment := fun i j h ↦ absurd (Subsingleton.elim i j) h } := by
  have := smooth_of_charZero (k := ℂ) (H := G.functions)
  refine IsCotangentRestriction.exists_symplecticSubvariety ⟨T, e, AlgHom.id ℂ _, hT,
    fun x ↦ ⟨fun hx y _ ↦ ?_, fun hx ↦ ?_⟩, fun z ↦ ⟨z, rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl,
    fun _ ↦ rfl⟩ ⟨∅, (Set.eq_univ_of_forall fun _ _ h ↦ h.elim).symm⟩
  · rw [(map_eq_zero_iff e e.injective).1 hx, map_zero]
  · exact (map_eq_zero_iff e e.injective).2
      (ext_cotangentEval fun g ν ↦ (hx (g, ν) trivial).trans (map_zero _).symm)

/-- Every affine slice of a connected semisimple group has a variety `G × S`. -/
theorem exists_points_eq_prod [ConnectedSpace (PrimeSpectrum G.functions)]
    [LieAlgebra.IsSemisimple ℂ G.LieAlg] (hS : IsRegularSlice S) :
    ∃ X : SymplecticSubvariety G,
      X.points = Set.univ ×ˢ (S : Set (Module.Dual ℂ G.LieAlg)) := by
  have := smooth_of_charZero (k := ℂ) (H := G.functions)
  rcases subsingleton_or_nontrivial G.LieAlg with h0 | h0
  · exact (exists_symplecticSubvariety_point hS).imp fun _ h ↦ h.1
  · obtain ⟨h, e, f, hehf⟩ := CurveTorsor.exists_principalTriple (k := ℂ) (H := G.functions)
    exact (exists_symplecticSubvariety_of_isRegularSlice hehf hS).imp fun _ h ↦ h.1

open SpecialLinearLie in
/-- For `SL_{m+1}` there is one over an affine space of dimension `m` through the Jordan block. -/
theorem exists_points_eq_prod_jordan {m : ℕ} (hm : 0 < m) :
    ∃ (e : (specialLinear (m + 1)).LieAlg)
      (S : AffineSubspace ℂ (Module.Dual ℂ (specialLinear (m + 1)).LieAlg))
      (X : SymplecticSubvariety (specialLinear (m + 1))),
      mat e = jordan (m + 1) ∧ killingForm ℂ (specialLinear (m + 1)).LieAlg e ∈ S ∧
        Module.finrank ℂ S.direction = m ∧ X.points = Set.univ ×ˢ (S : Set _) := by
  have := connectedSpace_specialLinear m
  have := isSemisimple (m + 1)
  obtain ⟨e, h, f, hP, he, hfin⟩ := HamiltonianSliceSanity.exists_isPrincipal_jordan m hm
  let S := (slodowySlice hP.1).map (killingForm ℂ (specialLinear (m + 1)).LieAlg).toAffineMap
  obtain ⟨X, hX⟩ := exists_points_eq_prod (S := S)
    (isRegularSlice_of_isKostantSlice ⟨this, e, h, f, hP, AffineSubspace.coe_map _ _⟩)
  refine ⟨e, S, X, he, ⟨e, AffineSubspace.self_mem_mk' _ _, rfl⟩, ?_, hX⟩
  rw [AffineSubspace.map_direction]
  exact (killingVector.symm.finrank_map_eq _).trans hfin

/-- If `G × S` is symplectic, `S` is transversal to the orbits of its points. -/
theorem codisjoint_direction {X : SymplecticSubvariety G}
    (hX : X.points = Set.univ ×ˢ (S : Set (Module.Dual ℂ G.LieAlg)))
    {σ : Module.Dual ℂ G.LieAlg} (hσ : σ ∈ S) : Codisjoint S.direction (orbitTangent σ) := by
  have := smooth_of_charZero (k := ℂ) (H := G.functions)
  obtain ⟨T, e, π, hT, hker, hext, -⟩ := hX ▸ X.isCotangentRestriction
  by_contra hcod
  obtain ⟨L, hL0, hL⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 fun h ↦
    hcod (codisjoint_iff.2 h))
  obtain ⟨η, rfl⟩ := (Module.evalEquiv ℂ G.LieAlg).surjective L
  have hη (ξ : G.LieAlg) : σ ⁅η, ξ⁆ = 0 := by
    rw [← lie_skew, map_neg, neg_eq_zero]
    exact hL (Submodule.mem_sup_right ⟨ξ, rfl⟩)
  have hS {ν : Module.Dual ℂ G.LieAlg} (hν : ν ∈ S) : ν η = σ η :=
    sub_eq_zero.1 (hL (Submodule.mem_sup_left (S.vsub_mem_direction hν hσ)))
  refine hL0 ((map_eq_zero_iff _ (Module.evalEquiv ℂ G.LieAlg).injective).2
    (PointDerivation.ext fun φ ↦ ?_))
  obtain ⟨a, ha, hab⟩ := hext (π (e (baseFunction φ)))
  obtain ⟨x, rfl⟩ := e.surjective a
  have hx (g : G.Point) : cotangentEval g σ x = g φ := by
    have h1 := (hker (x - baseFunction φ)).1 (by rw [map_sub, map_sub, ha, sub_self]) (g, σ)
      ⟨trivial, hσ⟩
    rwa [map_sub, cotangentEval_baseFunction, sub_eq_zero] at h1
  have hb : π (e (fibreFunction η - algebraMap ℂ _ (σ η))) = 0 := (hker _).2 fun y hy ↦ by
    rw [map_sub, cotangentEval_fibreFunction, AlgHom.commutes, hS hy.2]
    exact sub_self _
  have h1 := hab (e (fibreFunction η - algebraMap ℂ _ (σ η)))
  rw [hb, map_zero, map_sub, map_sub, AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one, map_smul,
    (HamiltonianAction.bracket_one _ _).2, smul_zero, sub_zero, T.poisson.bracket_swap, map_neg,
    neg_eq_zero, ← e.apply_symm_apply (T.poisson.bracket _ _)] at h1
  have h2 := (hker _).1 h1 ((1 : PointGroup G).ofConv, σ) ⟨trivial, hσ⟩
  rw [cotangentEval_bracket_fibreFunction hT hη, neg_eq_zero,
    unitDerivative_eq (f := φ) fun k ↦ (hx _).trans (by rw [one_mul])] at h2
  exact h2.trans (by simp)

/-- The zero section is no symplectic subvariety. -/
theorem points_ne_zeroSection [Nontrivial G.LieAlg] (X : SymplecticSubvariety G) :
    X.points ≠ Set.univ ×ˢ {0} := fun h ↦ by
  let S₀ : AffineSubspace ℂ (Module.Dual ℂ G.LieAlg) := AffineSubspace.mk' 0 ⊥
  have h0 : ({0} : Set (Module.Dual ℂ G.LieAlg)) = S₀ := by
    ext ν
    simp [S₀, AffineSubspace.mem_mk']
  rw [h0] at h
  have h1 := codisjoint_direction h (AffineSubspace.self_mem_mk' _ _)
  rw [AffineSubspace.direction_mk', codisjoint_comm, codisjoint_bot] at h1
  obtain ⟨ν, hν⟩ := exists_ne (0 : Module.Dual ℂ G.LieAlg)
  obtain ⟨ξ, rfl⟩ := h1.ge (Submodule.mem_top (x := ν))
  exact hν (LinearMap.zero_comp _)

/-- Slices of a connected semisimple group have the same variety up to isomorphism. -/
theorem isomorphic_of_isRegularSlice [ConnectedSpace (PrimeSpectrum G.functions)]
    [LieAlgebra.IsSemisimple ℂ G.LieAlg] (hS : IsRegularSlice S) (hS' : IsRegularSlice S')
    {X X' : SymplecticSubvariety G}
    (h : X.points = Set.univ ×ˢ (S : Set (Module.Dual ℂ G.LieAlg)))
    (h' : X'.points = Set.univ ×ˢ (S' : Set (Module.Dual ℂ G.LieAlg))) :
    X.functions.Isomorphic X'.functions := by
  have := smooth_of_charZero (k := ℂ) (H := G.functions)
  obtain ⟨Y, Y', hY, hY', hYY⟩ : ∃ Y Y' : SymplecticSubvariety G,
      Y.points = Set.univ ×ˢ (S : Set (Module.Dual ℂ G.LieAlg)) ∧
      Y'.points = Set.univ ×ˢ (S' : Set (Module.Dual ℂ G.LieAlg)) ∧ Y.functions = Y'.functions := by
    rcases subsingleton_or_nontrivial G.LieAlg with h0 | h0
    · obtain ⟨Y, hY, h1⟩ := exists_symplecticSubvariety_point hS
      obtain ⟨Y', hY', h2⟩ := exists_symplecticSubvariety_point hS'
      exact ⟨Y, Y', hY, hY', h1.trans h2.symm⟩
    · obtain ⟨h, e, f, hehf⟩ := CurveTorsor.exists_principalTriple (k := ℂ) (H := G.functions)
      obtain ⟨Y, hY, h1⟩ := exists_symplecticSubvariety_of_isRegularSlice hehf hS
      obtain ⟨Y', hY', h2⟩ := exists_symplecticSubvariety_of_isRegularSlice hehf hS'
      exact ⟨Y, Y', hY, hY', h1.trans h2.symm⟩
  have h1 := isomorphic_of_points_eq (h.trans hY.symm)
  rw [hYY] at h1
  exact isomorphic_trans h1 (isomorphic_of_points_eq (hY'.trans h'.symm))

/-- The pairs `(g, ν)` are points of the subvariety, at which the moment map is `Ad*_g ν`. -/
theorem exists_point (X : SymplecticSubvariety G) {y : G.Point × Module.Dual ℂ G.LieAlg}
    (hy : y ∈ X.points) : ∃ ψ : X.functions.carrier →ₐ[ℂ] ℂ, ∀ ξ,
      ψ ((X.functions.action ()).comoment ξ) = y.2 (PointDerivation.adjoint (pointInv y.1) ξ) := by
  let χ : X.cotangent.carrier →ₐ[ℂ] ℂ :=
    (cotangentEval y.1 y.2).comp X.trivialization.symm.toAlgHom
  have hχ : ∀ a ∈ RingHom.ker X.restrict, χ a = 0 := fun a ha ↦
    (X.restrict_eq_zero_iff (X.trivialization.symm a)).1
      ((congrArg X.restrict (X.trivialization.apply_symm_apply a)).trans ha) y hy
  let δ := Ideal.quotientKerAlgEquivOfSurjective (surjective_restrict X)
  refine ⟨(Ideal.Quotient.liftₐ _ χ hχ).comp δ.symm.toAlgHom, fun ξ ↦ ?_⟩
  have hq : δ.symm ((X.functions.action ()).comoment ξ) =
      Ideal.Quotient.mk _ ((X.cotangent.action (.inl ())).comoment ξ) :=
    (AlgEquiv.symm_apply_eq _).2 (X.restrict_comoment ξ).symm
  refine (congrArg (Ideal.Quotient.liftₐ _ χ hχ) hq).trans ?_
  exact cotangentEval_comoment_left X.isCotangentTrivialization y.1 y.2 ξ

/-- All points of the subvariety are of this kind. -/
theorem exists_eq_of_point (X : SymplecticSubvariety G) (ψ : X.functions.carrier →ₐ[ℂ] ℂ) :
    ∃ y ∈ X.points, ∀ ξ,
      ψ ((X.functions.action ()).comoment ξ) = y.2 (PointDerivation.adjoint (pointInv y.1) ξ) := by
  obtain ⟨I, hI⟩ := X.isClosed
  let χ : G.CotangentFunctions →ₐ[ℂ] ℂ := (ψ.comp X.restrict).comp X.trivialization.toAlgHom
  let g : G.Point := χ.comp Algebra.TensorProduct.includeLeft
  let ν : Module.Dual ℂ G.LieAlg :=
    { toFun := fun η ↦ χ (fibreFunction η)
      map_add' := fun η η' ↦ by simp [fibreFunction, TensorProduct.tmul_add]
      map_smul' := fun c η ↦ by simp [fibreFunction] }
  have hχ : χ = cotangentEval g ν := cotangentFunctions_algHom_ext
    (fun φ ↦ (cotangentEval_baseFunction g ν φ).symm)
    fun η ↦ (cotangentEval_fibreFunction g ν η).symm
  have hY : (g, ν) ∈ X.points := by
    rw [hI]
    intro x hx
    have h0 : X.restrict (X.trivialization x) = 0 := (X.restrict_eq_zero_iff x).2 fun y hy ↦ by
      rw [hI] at hy
      exact hy x hx
    exact (DFunLike.congr_fun hχ x).symm.trans ((congrArg ψ h0).trans (map_zero ψ))
  exact ⟨(g, ν), hY, fun ξ ↦ (congrArg ψ ((X.restrict_comoment ξ).symm.trans
    (congrArg X.restrict (X.trivialization.apply_symm_apply _).symm))).trans
      ((DFunLike.congr_fun hχ _).trans
        (cotangentEval_comoment_left X.isCotangentTrivialization g ν ξ))⟩

/-- Left translations preserve the subvariety. -/
theorem mul_mem (X : SymplecticSubvariety G) (k : PointGroup G) {g : G.Point}
    {ν : Module.Dual ℂ G.LieAlg} (hg : (g, ν) ∈ X.points) :
    ((k * toConv g).ofConv, ν) ∈ X.points := by
  obtain ⟨I, hI⟩ := X.isClosed
  rw [hI]
  intro x hx
  have h0 : X.restrict (X.trivialization x) = 0 := (X.restrict_eq_zero_iff x).2 fun y hy ↦ by
    rw [hI] at hy
    exact hy x hx
  let a : HamiltonianAction X.cotangent.poisson G := X.cotangent.action (.inl ())
  have h1 : X.restrict (a.act (k⁻¹).ofConv (X.trivialization x)) = 0 :=
    (X.restrict_act _ _).trans ((congrArg _ h0).trans (map_zero _))
  have h2 := (X.restrict_eq_zero_iff (X.trivialization.symm (a.act (k⁻¹).ofConv
    (X.trivialization x)))).1 ((congrArg X.restrict (X.trivialization.apply_symm_apply _)).trans h1)
    (g, ν) hg
  have h3 := (cotangentEval_act_left X.isCotangentTrivialization (k⁻¹).ofConv g ν
    (X.trivialization x)).symm.trans h2
  rwa [X.trivialization.symm_apply_apply, toConv_ofConv, inv_inv] at h3

/-- So the fibre of `T*G` over the unit is no symplectic subvariety if `G` has another point. -/
theorem points_ne_fibre {g : G.Point} (hg : g ≠ unitPoint) (X : SymplecticSubvariety G) :
    X.points ≠ {unitPoint} ×ˢ Set.univ := fun h ↦ by
  have h1 := mul_mem X (toConv g) (g := unitPoint) (ν := 0) (h.ge ⟨rfl, trivial⟩)
  rw [h, toConv_unitPoint, mul_one] at h1
  exact hg h1.1

/-- An element of the Lie algebra with moment zero is zero. -/
theorem eq_zero_of_comoment_eq_zero {X : SymplecticSubvariety G} (hX : X.points.Nonempty)
    {ξ : G.LieAlg} (hξ : (X.functions.action ()).comoment ξ = 0) : ξ = 0 := by
  have := smooth_of_charZero (k := ℂ) (H := G.functions)
  obtain ⟨⟨g, ν⟩, hg⟩ := hX
  have h1 := mul_mem X (toConv g)⁻¹ hg
  rw [inv_mul_cancel, ← toConv_unitPoint, ofConv_toConv] at h1
  exact HamiltonianAlgebra.eq_zero_of_comoment_eq_zero X.isCotangentTrivialization
    (surjective_restrict X) (fun x hx ↦ (X.restrict_eq_zero_iff x).1 hx (unitPoint, ν) h1)
    X.restrict_act hξ

end SymplecticSubvarietySanity

end
