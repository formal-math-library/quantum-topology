/-
Tests for the objects of degree one of the centre of twisted graded vector spaces.
-/
import Canon.Published.TwistedDouble.CentralRep
import Canon.Published.TwistedDouble.DegreeOne
import Canon.TensorCat.Lagrangian
import Mathlib

/-!
# Tests for the objects of degree one of the centre of twisted graded vector spaces

* The objects of degree one are sums of copies of the unit object of `Vec_G^ω`.
* Over a field the functor to the representations is an equivalence of braided categories; it sends
  the central object of a representation to the representation.
* For a finite group the objects of degree one form a Lagrangian subcategory of the centre.
* Tensor products in coordinates.
* A line of degree `g ≠ 1` is not of degree one.
-/

namespace Published.TwistedDouble

namespace DegreeOneSanity

open CategoryTheory MonoidalCategory TensorCat groupCohomology Module Limits TensorProduct

section

universe u v w

variable {k : Type u} [CommRing k] {G : Type v} [Group G] (ω : mulCocycles₃ G kˣ)

/-- The exchange matrices of the central object of a representation. -/
theorem exchange_centralRep {V : Type w} [AddCommGroup V] [Module k V] {ι : Type} [Fintype ι]
    [DecidableEq ι] (π : Representation k G V) (b : Basis ι k V) (g : G) :
    exchange (centralRep ω π b) g = (unitScalar ω g : k) • repMatrix π b g⁻¹ :=
  exchange_halfBraidingOfExchange _ _ _ _ _

/-- The operators of the central object of a representation are those of the representation. -/
theorem degreeOneMat_centralRep {V : Type w} [AddCommGroup V] [Module k V] {ι : Type} [Fintype ι]
    [DecidableEq ι] (π : Representation k G V) (b : Basis ι k V) (g : G) :
    degreeOneMat (centralRep ω π b) g = repMatrix π b g := by
  obtain ⟨N, hN⟩ : ∃ N : Matrix ι ι k, N = degreeOneMat (centralRep ω π b) g := ⟨_, rfl⟩
  have e : ((((unitScalar ω g)⁻¹ : kˣ) : k) • ((unitScalar ω g : k) • repMatrix π b g⁻¹)) * N =
      1 := by
    rw [hN, ← exchange_centralRep]
    exact exchange_mul_degreeOneMat (centralRep ω π b) g
  rw [smul_smul, Units.inv_mul, one_smul] at e
  refine hN.symm.trans (left_inv_eq_right_inv (mul_eq_one_comm.1 e) ?_)
  rw [← repMatrix_mul, mul_inv_cancel, repMatrix_one]

/-- Property. The functor sends the central object of a representation to the representation. -/
theorem nonempty_iso_centralRep {V : Type u} [AddCommGroup V] [Module k V] [Module.Finite k V]
    {ι : Type} [Fintype ι] [DecidableEq ι] (π : Representation k G V) (b : Basis ι k V) :
    Nonempty ((degreeOneRep ω).obj ⟨centralRep ω π b, fun _ => rfl⟩ ≅ FDRep.of π) := by
  refine ⟨Action.mkIso (LinearEquiv.toFGModuleCatIso b.equivFun.symm) fun g => ?_⟩
  refine InducedCategory.hom_ext (ModuleCat.hom_ext (LinearMap.ext fun (v : ι → k) => ?_))
  change b.equivFun.symm (Matrix.vecMul v (degreeOneMat (centralRep ω π b) g)) =
    π g (b.equivFun.symm v)
  refine (congrArg (fun M => b.equivFun.symm (Matrix.vecMul v M))
    (degreeOneMat_centralRep ω π b g)).trans ?_
  rw [LinearEquiv.symm_apply_eq, repMatrix, Matrix.vecMul_transpose]
  have h := LinearMap.toMatrix_mulVec_repr b b (π g) (b.equivFun.symm v)
  rw [← b.equivFun_apply, LinearEquiv.apply_symm_apply] at h
  exact h

/-- Property. The functor is faithful. -/
theorem faithful : (degreeOneRep ω).Faithful where
  map_injective {X Y f f'} h := by
    refine InducedCategory.hom_ext (DrinfeldCenter.hom_ext (VecG.mat_injective ?_))
    have h' := congrArg (fun F => F.hom.hom.hom) h
    exact Matrix.toLinearMapRight'.injective h'

/-- A degree-preserving matrix that commutes with the operators of all elements commutes with the
exchange matrices. -/
theorem exchange_mul_of_degreeOneMat {X Y : DrinfeldCenter (VecG k ω)}
    {M : Matrix (space X).ι (space Y).ι k} {g : G}
    (h : degreeOneMat X g * M = M * degreeOneMat Y g) : exchange X g * M = M * exchange Y g := by
  rw [degreeOneMat, degreeOneMat, Matrix.smul_mul, Matrix.mul_smul] at h
  have h' := congrArg (fun N => (((unitScalar ω g)⁻¹ : kˣ) : k) • N) h
  simp only [smul_smul, Units.inv_mul, one_smul] at h'
  calc exchange X g * M = exchange X g * (M * exchangeInv Y g) * exchange Y g := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, exchangeInv_mul_exchange, Matrix.mul_one]
    _ = M * exchange Y g := by
        rw [← h', ← Matrix.mul_assoc, exchange_mul_exchangeInv, Matrix.one_mul]

/-- Property. The functor is full. -/
theorem full : (degreeOneRep ω).Full where
  map_surjective {X Y} F := by
    obtain ⟨L, hL⟩ : ∃ L : ((space X.obj).ι → k) →ₗ[k] ((space Y.obj).ι → k), L = F.hom.hom.hom :=
      ⟨_, rfl⟩
    have hM : ∀ v : (space X.obj).ι → k, Matrix.vecMul v (LinearMap.toMatrixRight' L) = L v :=
      fun v => congrArg (fun T => T v) (LinearMap.toMatrixRight'.symm_apply_apply L)
    have hg : ∀ g, degreeOneMat X.obj g * LinearMap.toMatrixRight' L =
        LinearMap.toMatrixRight' L * degreeOneMat Y.obj g := fun g => by
      refine Matrix.toLinearMapRight'.injective (LinearMap.ext fun v => ?_)
      rw [Matrix.toLinearMapRight'_apply, Matrix.toLinearMapRight'_apply, ← Matrix.vecMul_vecMul,
        ← Matrix.vecMul_vecMul, hM, hM, hL]
      exact congrArg (fun T => T.hom.hom v) (F.comm g)
    refine ⟨⟨homOfCommute (VecG.ofMat (LinearMap.toMatrixRight' L) fun i j h =>
      absurd ((X.property i).trans (Y.property j).symm) h) fun g =>
        exchange_mul_of_degreeOneMat ω (hg g)⟩, ?_⟩
    refine Action.Hom.ext (InducedCategory.hom_ext (ModuleCat.hom_ext (LinearMap.ext
      fun (v : (space X.obj).ι → k) => ?_)))
    rw [← hL]
    exact hM v

/-- Property. The functor is linear. -/
theorem linear : (degreeOneRep ω).Linear k where
  map_smul f c := by
    refine Action.Hom.ext (InducedCategory.hom_ext (ModuleCat.hom_ext (LinearMap.ext
      fun v => ?_)))
    exact Matrix.vecMul_smul v c _

/-- The exchange matrix of an object of degree one at the identity is the identity. -/
theorem exchange_one_of_degreeOne {X : DrinfeldCenter (VecG k ω)} (hX : degreeOne ω X) :
    exchange X 1 = 1 := by
  have e := exchange_mul_degreeOneMat X 1
  rwa [degreeOneMat_one hX, Matrix.mul_one, unitScalar, cocycle_one_mid_one, mul_one, inv_one,
    inv_one, Units.val_one, one_smul] at e

/-- The braiding of two objects of degree one in coordinates. -/
theorem mat_braiding {X Y : DrinfeldCenter (VecG k ω)} (hX : degreeOne ω X) (hY : degreeOne ω Y)
    (i i' : (space X).ι) (j j' : (space Y).ι) :
    VecG.mat ((DrinfeldCenter.forget _).map (β_ X Y).hom) (i, j) (j', i') =
      if j = j' then (if i = i' then 1 else 0) else 0 := by
  rw [DrinfeldCenter.forget_map_braiding_hom]
  refine (halfBraiding_apply X (space Y) i j j' i').trans ?_
  rw [hY j, exchange_one_of_degreeOne ω hX, Matrix.one_apply]

/-- The flip of a pure tensor in coordinates. -/
theorem sum_flip {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (v : ι → k)
    (w : κ → k) (B : ι × κ → k) (q : κ × ι)
    (hB : ∀ i j, B (i, j) = if j = q.1 then (if i = q.2 then 1 else 0) else 0) :
    ∑ p, funTensor k ι κ (v ⊗ₜ w) p * B p = funTensor k κ ι (w ⊗ₜ v) q := by
  simp [funTensor_tmul, Fintype.sum_prod_type, hB, mul_comm]

/-- Property. The functor turns the braiding of the centre into the flip. -/
theorem braided (X Y : (degreeOne ω).FullSubcategory) :
    Functor.LaxMonoidal.μ (degreeOneRep ω) X Y ≫ (degreeOneRep ω).map (β_ X Y).hom =
      (β_ ((degreeOneRep ω).obj X) ((degreeOneRep ω).obj Y)).hom ≫
        Functor.LaxMonoidal.μ (degreeOneRep ω) Y X := by
  refine Action.Hom.ext (InducedCategory.hom_ext (ModuleCat.hom_ext
    (TensorProduct.ext' fun (v : (space X.obj).ι → k) (w : (space Y.obj).ι → k) => ?_)))
  refine funext fun q => ?_
  exact sum_flip v w _ q fun i j => mat_braiding ω X.property Y.property i q.2 j q.1

/-- The functor with its monoidal structure is braided. -/
noncomputable instance : (degreeOneRep ω).Braided where
  braided := braided ω

end

section

universe u

variable {k : Type u} [Field k] {G : Type u} [Group G] (ω : mulCocycles₃ G kˣ)

/-- Property. Over a field every representation comes from an object of degree one. -/
theorem essSurj : (degreeOneRep ω).EssSurj where
  mem_essImage V :=
    ⟨⟨centralRep ω V.ρ (Module.finBasis k V), fun _ => rfl⟩,
      nonempty_iso_centralRep ω V.ρ (Module.finBasis k V)⟩

/-- Property. Over a field the functor is an equivalence. -/
theorem isEquivalence : (degreeOneRep ω).IsEquivalence where
  faithful := faithful ω
  full := full ω
  essSurj := essSurj ω

/-- An object of the centre on which the identity factors through an object of degree one is of
degree one. -/
theorem deg_eq_one {X : VecG k ω} {i : X.ι} {Y : VecG k ω} (hY : ∀ j, Y.deg j = 1) (f : X ⟶ Y)
    (g : Y ⟶ X) (h : VecG.mat (f ≫ g) i i ≠ 0) : X.deg i = 1 := by
  by_contra hi
  refine h ((VecG.mat_comp_apply _ _ _ _).trans (Finset.sum_eq_zero fun j _ => ?_))
  rw [VecG.mat_eq_zero f fun e => hi (e.trans (hY j)), zero_mul]

/-- Property. The objects of degree one are those that the forgetful functor sends to a direct sum
of copies of the unit object. -/
theorem degreeOne_iff (X : DrinfeldCenter (VecG k ω)) : degreeOne ω X ↔
    ∃ n, Nonempty ((DrinfeldCenter.forget _).obj X ≅ VecG.Obj.of k ω (Fin n) fun _ => 1) := by
  refine ⟨fun h => ⟨_, ⟨VecG.monoIso (Fintype.equivFin (space X).ι) (fun i => (h i).symm)
    fun _ => 1⟩⟩, ?_⟩
  rintro ⟨n, ⟨f⟩⟩ i
  refine deg_eq_one ω (fun _ => rfl) f.hom f.inv ?_
  rw [f.hom_inv_id]
  exact (Matrix.one_apply_eq i).trans_ne one_ne_zero

/-- The double braiding of two objects of the centre in coordinates. -/
theorem mat_double_braiding (X Y : DrinfeldCenter (VecG k ω)) (i : (space X).ι)
    (j j' : (space Y).ι) :
    VecG.mat ((DrinfeldCenter.forget _).map ((β_ X Y).hom ≫ (β_ Y X).hom)) (i, j) (i, j') =
      exchange X ((space Y).deg j) i i * exchange Y ((space X).deg i) j j' := by
  rw [Functor.map_comp, DrinfeldCenter.forget_map_braiding_hom,
    DrinfeldCenter.forget_map_braiding_hom]
  refine (VecG.mat_comp_apply _ _ _ _).trans
    ((Finset.sum_eq_single (j, i) ?_ fun h => absurd (Finset.mem_univ _) h).trans ?_)
  · rintro ⟨j₁, i₁⟩ _ h
    by_cases hj : j = j₁
    · refine mul_eq_zero_of_right _ ((halfBraiding_apply Y (space X) j₁ i₁ i j').trans (if_neg ?_))
      exact fun hi => h (Prod.ext hj.symm hi)
    · exact mul_eq_zero_of_left ((halfBraiding_apply X (space Y) i j j₁ i₁).trans (if_neg hj)) _
  · exact congrArg₂ (· * ·) ((halfBraiding_apply X (space Y) i j j i).trans (if_pos rfl))
      ((halfBraiding_apply Y (space X) j i i j').trans (if_pos rfl))

/-- The exchange matrices of two objects that centralize each other. -/
theorem exchange_of_centralize {X Y : DrinfeldCenter (VecG k ω)} (h : Centralize X Y)
    (i : (space X).ι) (j j' : (space Y).ι) :
    exchange X ((space Y).deg j) i i * exchange Y ((space X).deg i) j j' =
      if j = j' then 1 else 0 := by
  rw [← mat_double_braiding, h]
  change (1 : Matrix ((space X).ι × (space Y).ι) ((space X).ι × (space Y).ι) k) (i, j) (i, j') = _
  simp [Matrix.one_apply]

/-- Property. Objects of degree one centralize each other. -/
theorem centralize {X Y : DrinfeldCenter (VecG k ω)} (hX : degreeOne ω X) (hY : degreeOne ω Y) :
    Centralize X Y := by
  have := faithful ω
  have e := (SymmetricCategory.ofFaithful (degreeOneRep ω)).symmetry ⟨X, hX⟩ ⟨Y, hY⟩
  have e' := congrArg InducedCategory.Hom.hom e
  exact e'

/-- Property. Only objects of degree one centralize all objects of degree one. -/
theorem deg_eq_one_of_centralize [Finite G] {X : DrinfeldCenter (VecG k ω)}
    (h : ∀ Y, degreeOne ω Y → Centralize X Y) : degreeOne ω X := by
  intro i
  obtain ⟨b⟩ : Nonempty (Basis (Fin (Nat.card G)) k (MonoidAlgebra k G)) :=
    ⟨(Basis.ofRepr (MonoidAlgebra.coeffLinearEquiv k)).reindex (Finite.equivFin G)⟩
  have e : (exchange X 1 i i * (unitScalar ω ((space X).deg i) : k)) •
      repMatrix (Representation.leftRegular k G) b ((space X).deg i)⁻¹ = 1 := by
    ext j j'
    have h' := exchange_of_centralize ω (h (centralRep ω (Representation.leftRegular k G) b)
      fun _ => rfl) i j j'
    rw [exchange_centralRep] at h'
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_assoc]
    exact h'
  obtain ⟨c, hc⟩ : ∃ c, c = exchange X 1 i i * (unitScalar ω ((space X).deg i) : k) := ⟨_, rfl⟩
  rw [← hc, repMatrix, ← Matrix.transpose_smul, Matrix.transpose_eq_one, ← map_smul,
    ← LinearMap.toMatrix_id b, EmbeddingLike.apply_eq_iff_eq] at e
  have e' := congrArg (fun T => (T (MonoidAlgebra.single 1 1)).coeff 1) e
  by_contra hi
  simp [hi] at e'

/-- Property. For a finite group the objects of degree one form a Lagrangian subcategory. -/
theorem isLagrangianSubcategory [Finite G] : IsLagrangianSubcategory k (degreeOne ω) where
  isMonoidal := inferInstance
  isStableUnderRetracts := ⟨fun {X Y} r hY i => by
    refine deg_eq_one ω hY ((DrinfeldCenter.forget _).map r.i)
      ((DrinfeldCenter.forget _).map r.r) ?_
    rw [← Functor.map_comp, r.retract]
    exact ((Matrix.one_apply_eq i).trans_ne one_ne_zero)⟩
  prop_biprod {X Y} b hb hX hY i := by
    by_contra hi
    have h₁ : VecG.mat ((DrinfeldCenter.forget _).map (b.fst ≫ b.inl)) i i = 0 := by
      rw [Functor.map_comp]
      exact not_ne_iff.1 fun h => hi (deg_eq_one ω hX _ _ h)
    have h₂ : VecG.mat ((DrinfeldCenter.forget _).map (b.snd ≫ b.inr)) i i = 0 := by
      rw [Functor.map_comp]
      exact not_ne_iff.1 fun h => hi (deg_eq_one ω hY _ _ h)
    have h := congrArg (fun f => VecG.mat ((DrinfeldCenter.forget _).map f) i i)
      (IsBilimit.binary_total hb)
    have h₃ : (0 : k) + 0 = 1 := (congrArg₂ (· + ·) h₁ h₂).symm.trans
      (h.trans (Matrix.one_apply_eq i))
    exact zero_ne_one ((add_zero 0).symm.trans h₃)
  isTannakian := by
    have := isEquivalence ω
    exact ⟨G, inferInstance, inferInstance, (degreeOneRep ω).asEquivalence,
      (inferInstance : (degreeOneRep ω).Braided), linear ω⟩
  centralizer_eq := by
    ext X
    exact ⟨deg_eq_one_of_centralize ω, fun hX Y hY => centralize ω hX hY⟩

end

section

universe u v

variable {k : Type u} [CommRing k] {G : Type v} [Group G] (ω : mulCocycles₃ G kˣ)

/-- Value. The tensor product of two vectors in coordinates. -/
theorem degreeOneMonoidal_μ (X Y : (degreeOne ω).FullSubcategory) (v : (space X.obj).ι → k)
    (w : (space Y.obj).ι → k) : ((degreeOneMonoidal ω).μIso X Y).hom.hom.hom.hom (v ⊗ₜ w) =
      fun p : (space X.obj).ι × (space Y.obj).ι => v p.1 * w p.2 :=
  funext fun p => funTensor_tmul v w p

/-- Non-example. For a commutative group and the trivial cocycle a line of degree `g ≠ 1` is an
object of the centre, with flips as half-braiding, and it is not of degree one. -/
theorem exists_not_degreeOne {A : Type v} [CommGroup A] {g : A} (hg : g ≠ 1) :
    ∃ X : DrinfeldCenter (VecG k (1 : mulCocycles₃ A kˣ)), ¬ degreeOne 1 X := by
  refine ⟨DrinfeldCenter.mk (VecG.single k 1 g) (halfBraidingOfExchange (E := fun _ => 1)
    (F := fun _ => 1) (fun h _ _ e => absurd (mul_comm g h) e)
    (fun h _ _ e => absurd (mul_comm h g) e) (fun _ => one_mul 1) fun h h' i l => ?_),
    fun h => hg (h PUnit.unit)⟩
  change (1 : Matrix PUnit PUnit k) i l = ∑ j : PUnit, (((1 : kˣ)⁻¹ : kˣ) : k) *
    ((1 : Matrix PUnit PUnit k) i j * (((1 : kˣ) : k) * ((1 : Matrix PUnit PUnit k) j l *
      (((1 : kˣ)⁻¹ : kˣ) : k))))
  simp

end

/-- Value. The number `1` is the vector of the unit object with coordinate `1`. -/
theorem degreeOneMonoidal_ε : (degreeOneMonoidal (1 : mulCocycles₃ ℤˣ ℚˣ)).εIso.hom.hom.hom.hom
    (1 : ℚ) = fun _ : PUnit => (1 : ℚ) :=
  rfl

/-- Example. The central object of a representation is of degree one. -/
theorem degreeOne_centralRep (π : Representation ℚ ℤˣ ℚ) :
    degreeOne 1 (centralRep 1 π (Basis.singleton PUnit ℚ)) :=
  fun _ => rfl

/-- Value. If `-1` acts on the line by the sign, it does so on the central object. -/
theorem degreeOneRep_sign (π : Representation ℚ ℤˣ ℚ) (h : π (-1) 1 = -1) :
    ((degreeOneRep 1).obj ⟨centralRep 1 π (Basis.singleton PUnit ℚ), fun _ => rfl⟩).ρ (-1)
      (fun _ : PUnit => (1 : ℚ)) = fun _ : PUnit => (-1 : ℚ) := by
  refine (congrArg (Matrix.vecMul fun _ : PUnit => (1 : ℚ))
    (degreeOneMat_centralRep 1 π (Basis.singleton PUnit ℚ) (-1))).trans ?_
  refine funext fun _ : PUnit => ?_
  simp [repMatrix, Matrix.vecMul, dotProduct, Matrix.transpose_apply, LinearMap.toMatrix_apply, h]

end DegreeOneSanity

end Published.TwistedDouble
