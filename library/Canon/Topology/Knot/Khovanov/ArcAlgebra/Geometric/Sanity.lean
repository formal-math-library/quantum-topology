import Canon.Lemmas.ComplementaryLemmas.GeometricBimodule.Complexes
import Canon.Topology.Knot.Khovanov.ArcAlgebra.Geometric
import Canon.Topology.Knot.Khovanov.ArcAlgebra.Module.Sanity
import Canon.Topology.Knot.Khovanov.Functor.Bimodule.Sanity
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

noncomputable section

open CategoryTheory Limits
open scoped TensorProduct Bicategory

namespace Khovanov.GeometricSanity

open ModuleSanity

variable {k m n : ℕ}

/-- The zero `(m, n)`-bimodule. -/
def zeroBimodule (m n : ℕ) : ArcBimodule m n where
  carrier := PUnit
  grading := degreeZero PUnit
  isInternal := isInternal_degreeZero PUnit
  actLeft := 0
  actRight := 0
  actLeft_mul _ _ _ := Subsingleton.elim _ _
  actLeft_one _ := Subsingleton.elim _ _
  actRight_mul _ _ _ := Subsingleton.elim _ _
  actRight_one _ := Subsingleton.elim _ _
  act_comm _ _ _ := Subsingleton.elim _ _
  actLeft_mem _ _ _ _ _ _ := by simp only [LinearMap.zero_apply]; exact zero_mem _
  actRight_mem _ _ _ _ _ _ := by simp only [LinearMap.zero_apply]; exact zero_mem _

instance (m n : ℕ) : Subsingleton (zeroBimodule m n).carrier :=
  inferInstanceAs (Subsingleton PUnit)

/-- Non-instance: `id : ℤ → ℤ{1}` (degree `0` to degree `1`) is not a morphism of
`(0, 0)`-bimodules: morphisms preserve degrees. -/
theorem not_hom_scalar_shift :
    ¬ ∃ f : scalarBimodule ⟶ (ArcBimodule.shift 1).obj scalarBimodule, f.1 = LinearMap.id := by
  rintro ⟨f, hf⟩
  have h := f.2.2.2 0 (1 : ℤ) (by show (1 : ℤ) ∈ degreeZero ℤ 0; simp only [degreeZero, ↓reduceIte,
      Submodule.mem_top])
  rw [hf] at h
  change (1 : ℤ) ∈ degreeZero ℤ (0 - 1) at h
  simp only [degreeZero, zero_sub, Int.reduceNeg, neg_eq_zero, one_ne_zero, ↓reduceIte,
      Submodule.mem_bot] at h

/-- Non-instance: the degree-`0` projection `1 ↦ 1`, `X ↦ 0` of `H¹` is grading-preserving but not
a bimodule endomorphism (`X · 1 = X`). -/
theorem not_endo_regular_fst :
    ¬ ∃ f : regularBimodule1 ⟶ regularBimodule1, f.1 1 = 1 ∧ f.1 DualNumber.eps = 0 := by
  rintro ⟨f, h1, he⟩
  obtain ⟨hX, -⟩ := regularBimodule1_act_eps
  have h := f.2.1 (ArcAlgebra.single ℤ (DualNumber ℤ) ArcAlgebra.Sanity.arc1
    ArcAlgebra.Sanity.arc1 (⨂ₜ[ℤ] _, DualNumber.eps)) 1
  rw [hX, he, h1, hX] at h
  change (0 : DualNumber ℤ) = DualNumber.eps at h
  exact absurd (congrArg TrivSqZeroExt.snd h) (by simp only [TrivSqZeroExt.snd_zero,
      DualNumber.snd_eps, zero_ne_one, not_false_eq_true])

/-- Degenerate: the zero bimodule is a zero object of `(m, n)`-bimodules. -/
theorem isZero_zeroBimodule : IsZero (zeroBimodule m n) :=
  (IsZero.iff_id_eq_zero _).2 (Subtype.ext (LinearMap.ext fun _ => Subsingleton.elim _ _))

/-- `{1}` moves `ℤ` (degree `0`) to degree `1`, `M{s}_j = M_{j-s}`. -/
theorem one_mem_shift_scalar :
    (1 : ℤ) ∈ ((ArcBimodule.shift 1).obj scalarBimodule).grading 1 ∧
      (1 : ℤ) ∉ ((ArcBimodule.shift 1).obj scalarBimodule).grading (-1) := by
  constructor
  · show (1 : ℤ) ∈ degreeZero ℤ (1 - 1); simp only [degreeZero, sub_self, ↓reduceIte,
      Submodule.mem_top]
  · show (1 : ℤ) ∉ degreeZero ℤ (-1 - 1); simp only [degreeZero, Int.reduceNeg, Int.reduceSub,
      neg_eq_zero, OfNat.ofNat_ne_zero, ↓reduceIte, Submodule.mem_bot, one_ne_zero,
      not_false_eq_true]

/-- Degenerate: the zero bimodule is geometric (the empty direct sum). -/
theorem isGeometric_zeroBimodule : (zeroBimodule m n).IsGeometric :=
  ⟨0, Fin.elim0, Fin.elim0, LinearEquiv.ofSubsingleton _ _,
    ⟨fun j v => ⟨fun _ i => i.elim0, fun _ => by rw [Subsingleton.elim v 0]; exact zero_mem _⟩,
      fun _ _ i => i.elim0, fun _ _ i => i.elim0⟩⟩

/-- Characterisation: the grading shift preserves being geometric, so `M{s}` is geometric if `M`
is. -/
theorem isGeometric_shift (s : ℤ) {M : ArcBimodule m n} (hM : M.IsGeometric) :
    ((ArcBimodule.shift s).obj M).IsGeometric := by
  obtain ⟨r, a, t, e, h⟩ := hM
  exact ⟨r, a, fun i => s + t i, e,
    ⟨fun j v => (h.1 (j - s) v).trans (by simp only [sub_sub]; exact Iff.rfl), h.2, h.3⟩⟩

/-- Closure: `F(a)` is geometric, the one-summand sum `F(a){0}`. -/
theorem isGeometric_diagram (a : FlatTangle m n) (h : DiagramBimodule.IsArcBimodule a) :
    (DiagramBimodule.toArcBimodule a h).IsGeometric :=
  ⟨1, fun _ => a, fun _ => 0, (LinearEquiv.funUnique (Fin 1) ℤ (DiagramBimodule a)).symm,
    ⟨fun j v => by simp only [sub_zero]; exact ⟨fun h _ => h, fun h => h 0⟩,
      fun _ _ _ => rfl, fun _ _ _ => rfl⟩⟩

/-- Degenerate: the module's `0` is a zero object of `(m, n)`-bimodules. -/
theorem isZero_arcZero : IsZero (ArcBimodule.zero m n) :=
  (IsZero.iff_id_eq_zero _).2 (Subtype.ext (LinearMap.ext fun _ => Subsingleton.elim _ _))

/-- Closure: the module's `0` is geometric (the empty sum). -/
theorem isGeometric_arcZero : (ArcBimodule.zero m n).IsGeometric :=
  ⟨0, Fin.elim0, Fin.elim0, LinearEquiv.ofSubsingleton _ _,
    ⟨fun j v => ⟨fun _ i => i.elim0, fun _ => by rw [Subsingleton.elim v 0]; exact zero_mem _⟩,
      fun _ _ i => i.elim0, fun _ _ i => i.elim0⟩⟩

/-- Closure: `M × N` is geometric if `M`, `N` are (the point of the biproduct bicone of `Sᵐₙ`). -/
theorem isGeometric_prod {M N : ArcBimodule m n} (hM : M.IsGeometric) (hN : N.IsGeometric) :
    (M.prod N).IsGeometric :=
  (GeometricBimodule.prodBicone ⟨M, hM⟩ ⟨N, hN⟩).pt.property

/-- The zero bimodule as an object of `Sᵐₙ`. -/
abbrev zeroGeometric (m n : ℕ) : GeometricBimodule m n :=
  ⟨zeroBimodule m n, isGeometric_zeroBimodule⟩

/-- Agreement: `{s}` on `Sᵐₙ` is `{s}` on the underlying bimodules (not `{-s}`). -/
theorem shift_comp_ι (s : ℤ) :
    GeometricBimodule.shift (m := m) (n := n) s ⋙ ObjectProperty.ι _ =
      ObjectProperty.ι _ ⋙ ArcBimodule.shift s := rfl

/-- Characterisation: `(v x) ⊗ w = v ⊗ (x w)` in `M ⊗_{Hᵐ} N`. -/
theorem balanced_mk (M : ArcBimodule k m) (N : ArcBimodule m n) (v : M.carrier)
    (x : ArcRing m) (w : N.carrier) :
    (Submodule.Quotient.mk (M.actRight v x ⊗ₜ w) : BalancedTensor M.actRight N.actLeft) =
      Submodule.Quotient.mk (v ⊗ₜ N.actLeft x w) :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨v, x, w, rfl⟩)

/-- Non-degeneracy: `1 ⊗ 1 ≠ 0` in `ℤ ⊗_{H⁰} ℤ` (multiplication is balanced). -/
theorem mk_one_tmul_one_ne_zero :
    (Submodule.Quotient.mk ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ)) :
      BalancedTensor scalarBimodule.actRight scalarBimodule.actLeft) ≠ 0 := by
  have hφ : balancedRel scalarBimodule.actRight scalarBimodule.actLeft ≤
      LinearMap.ker (TensorProduct.lift (LinearMap.mul ℤ ℤ)) := Submodule.span_le.2 fun t ht => by
    obtain ⟨v, x, w, rfl⟩ := ht
    show TensorProduct.lift (LinearMap.mul ℤ ℤ) ((Khovanov.arcRingTrace 0 x * (show ℤ from v)) ⊗ₜ[ℤ]
      (show ℤ from w) - (show ℤ from v) ⊗ₜ[ℤ] (Khovanov.arcRingTrace 0 x * (show ℤ from w))) = 0
    rw [map_sub, TensorProduct.lift.tmul, TensorProduct.lift.tmul, LinearMap.mul_apply',
      LinearMap.mul_apply']
    ring
  intro h
  have h1 := congrArg (Submodule.liftQ _ _ hφ) h
  rw [map_zero] at h1
  change TensorProduct.lift (LinearMap.mul ℤ ℤ) ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ)) = 0 at h1
  rw [TensorProduct.lift.tmul, LinearMap.mul_apply', mul_one] at h1
  exact one_ne_zero h1

/-- Degenerate: `0 ⊗_{Hᵐ} N = 0` for any tensor product bifunctors. -/
theorem subsingleton_zero_tensor (T : GeometricBimodule.TensorBifunctors)
    (N : GeometricBimodule m n) :
    Subsingleton ((T.bimodule.obj (zeroGeometric k m)).obj N).obj.carrier := by
  have h0 : ∀ t : (zeroBimodule k m).carrier ⊗[ℤ] N.obj.carrier, t = 0 := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => rfl
    | tmul v w => rw [Subsingleton.elim v 0, TensorProduct.zero_tmul]
    | add a b ha hb => rw [ha, hb, add_zero]
  have hq : Subsingleton (BalancedTensor (zeroGeometric k m).obj.actRight N.obj.actLeft) := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [h0 x, h0 y]
  exact (T.bimoduleEquiv (zeroGeometric k m) N).symm.injective.subsingleton

/-- Characterisation: an object of `Kᵐₙ` vanishes below some degree. -/
theorem exists_isZero_below (K : GeometricHomotopyCategory m n) :
    ∃ a, ∀ i < a, IsZero (K.obj.as.X i) := by
  obtain ⟨a, b, ha, hb⟩ := K.property
  exact ⟨a, fun i hi => CochainComplex.isZero_of_isStrictlyGE (K := K.obj.as) a i hi⟩

/-- Characterisation: an object of `Kᵐₙ` vanishes above some degree. -/
theorem exists_isZero_above (K : GeometricHomotopyCategory m n) :
    ∃ b, ∀ i, b < i → IsZero (K.obj.as.X i) := by
  obtain ⟨a, b, ha, hb⟩ := K.property
  exact ⟨b, fun i hi => CochainComplex.isZero_of_isStrictlyLE (K := K.obj.as) b i hi⟩

/-- Characterisation: the identity 1-cell of `n` in `GB` is graded as `F(t)`, `t` the identity
diagram `Vert_{2n}` (no shift). -/
theorem gb_id_grading (G : GeometricBimoduleBicategory) (n : FlatTangle.TwoCategory.Obj) :
    letI := G.bicategory
    ∃ (t : FlatTangle n.as n.as)
      (e : ((G.homEquiv n n).functor.obj (𝟙 n)).obj.carrier ≃ₗ[ℤ] DiagramBimodule t),
      t.carrier = FlatTangle.vert n.as ∧ ∀ j v,
        v ∈ ((G.homEquiv n n).functor.obj (𝟙 n)).obj.grading j ↔
          e v ∈ DiagramBimodule.grading t j := by
  obtain ⟨t, e, ht, h⟩ := G.id_isDiagramSum n
  refine ⟨t, e.trans (LinearEquiv.funUnique (Fin 1) ℤ _), ht, fun j v => (h.1 j v).trans ?_⟩
  simp only [sub_zero]
  exact ⟨fun h => h default, fun h i => Subsingleton.elim default i ▸ h⟩

/-- Characterisation: the identity 1-cell of `K` is concentrated in degree `0`. -/
theorem hb_id_isZero (H : HomotopyBicategory) (n : FlatTangle.TwoCategory.Obj) {p : ℤ}
    (hp : p ≠ 0) :
    letI := H.bicategory
    IsZero (((H.homEquiv n n).functor.obj (𝟙 n)).obj.as.X p) := by
  obtain ⟨M, t, e, ⟨φ⟩, -⟩ := H.id_X n
  exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 M p hp).of_iso
    ((HomologicalComplex.eval _ _ p).mapIso φ)

/-- Characterisation (the sign of the total complex): the entry `g¹ ⊗ fʲ → g¹ ⊗ fʲ⁺¹` of the
differential of `f ≫ g` is `-(1 ⊗ d_f)`. -/
theorem hb_comp_d_right_one (H : HomotopyBicategory) {n m k : FlatTangle.TwoCategory.Obj}
    (f : letI := H.bicategory; n ⟶ m) (g : letI := H.bicategory; m ⟶ k) (j : ℤ) :
    letI := H.bicategory
    (H.compBicone f g (1 + j)).ι ⟨(1, j), rfl⟩ ≫ eqToHom (H.comp_X f g (1 + j)) ≫
        ((H.homEquiv n k).functor.obj (f ≫ g)).obj.as.d (1 + j) (1 + (j + 1)) ≫
          eqToHom (H.comp_X f g (1 + (j + 1))).symm ≫
            (H.compBicone f g (1 + (j + 1))).π ⟨(1, j + 1), rfl⟩ =
      -(H.gb.tensor.bimodule.obj (((H.homEquiv m k).functor.obj g).obj.as.X 1)).map
        (((H.homEquiv n m).functor.obj f).obj.as.d j (j + 1)) := by
  rw [H.comp_d_right f g 1 j, Int.negOnePow_one, Units.neg_smul, one_smul]

/-- Agreement: `ψ₁` is the inclusion degreewise. -/
theorem projInclusion_X (K : ProjArcHomotopyCategory n) (i : ℤ) :
    ((projInclusion n).obj K).obj.as.X i = (K.obj.as.X i).obj := rfl

section Derived

variable (n) [HasKernels (ArcModule n)] [HasCokernels (ArcModule n)]
  [HasFiniteProducts (ArcModule n)]
  [∀ {X Y : ArcModule n} (f : X ⟶ Y), IsIso (Abelian.coimageImageComparison f)]

/-- Agreement: `ψ₂` is `Qh` on objects. -/
theorem toDerived_obj (K : ArcHomotopyCategory n) :
    letI := Abelian.ofCoimageImageComparisonIsIso (C := ArcModule n)
    letI := HasDerivedCategory.standard (ArcModule n)
    ((ArcHomotopyCategory.toDerived n).obj K).obj = DerivedCategory.Qh.obj K.obj := rfl

/-- Characterisation: `ψ₂` sends (the class of) a quasi-isomorphism to an isomorphism. -/
theorem isIso_toDerived_map {K L : ArcHomotopyCategory n} (f : K.obj.as ⟶ L.obj.as)
    (hf : letI := Abelian.ofCoimageImageComparisonIsIso (C := ArcModule n); QuasiIso f) :
    IsIso ((ArcHomotopyCategory.toDerived n).map
      (ObjectProperty.homMk ((HomotopyCategory.quotient _ _).map f))) := by
  letI := Abelian.ofCoimageImageComparisonIsIso (C := ArcModule n)
  letI := HasDerivedCategory.standard (ArcModule n)
  rw [← ObjectProperty.isIso_hom_iff]
  change IsIso ((HomotopyCategory.quotient _ _ ⋙ DerivedCategory.Qh).map f)
  rw [NatIso.isIso_map_iff (DerivedCategory.quotientCompQhIso (ArcModule n)),
    DerivedCategory.isIso_Q_map_iff_quasiIso]
  exact hf

end Derived

/-- `F(Vert₂)`, the bimodule of the identity `(1, 1)`-tangle, as a graded `(1, 1)`-bimodule. -/
abbrev vert2Bimodule : ArcBimodule 1 1 :=
  DiagramBimodule.toArcBimodule vert2 isArcBimodule_vert2

/-- `F(Vert₂)` is geometric through the one-summand sum `F(Vert₂){0}`, `e` the identity
(Khovanov §2.8: `F(a)` is geometric, `a` the identity diagram `Vert₂` of §2.6.a). -/
theorem isDiagramSum_vert2 :
    vert2Bimodule.IsDiagramSum (fun _ : Fin 1 => vert2) (fun _ => 0)
      (LinearEquiv.funUnique (Fin 1) ℤ (DiagramBimodule vert2)).symm where
  mem_grading_iff j v := by
    simp only [sub_zero]
    exact ⟨fun h _ => h, fun h => h 0⟩
  actLeft _ _ _ := rfl
  actRight _ _ _ := rfl

/-- Agreement: `F(Vert₂)` is an object of `S¹₁`. -/
theorem isGeometric_vert2 : vert2Bimodule.IsGeometric := ⟨1, _, _, _, isDiagramSum_vert2⟩

/-- Closure: `F(Vert₂) × F(Vert₂)`, the biproduct in `S¹₁`, is geometric. -/
theorem isGeometric_prod_vert2 : (vert2Bimodule.prod vert2Bimodule).IsGeometric :=
  isGeometric_prod isGeometric_vert2 isGeometric_vert2

/-- `F(Vert₂)` as an object of `S¹₁`. -/
abbrev vert2Geometric : GeometricBimodule 1 1 := ⟨vert2Bimodule, isGeometric_vert2⟩

theorem vert2_ne_zero : (vert2Equiv.symm 1 : DiagramBimodule vert2) ≠ 0 := fun h =>
  one_ne_zero (vert2Equiv.symm.map_eq_zero_iff.1 h)

theorem not_isZero_vert2 : ¬ IsZero vert2Geometric := fun h =>
  vert2_ne_zero (LinearMap.congr_fun (congrArg (fun f => f.hom.1)
    ((IsZero.iff_id_eq_zero _).1 h)) (vert2Equiv.symm 1))

/-- Inhabitant of `K¹₁`: `F(Vert₂)` in degree `0`. -/
def vert2Complex : GeometricHomotopyCategory 1 1 :=
  ⟨(HomotopyCategory.quotient _ _).obj
      ((HomologicalComplex.single _ (.up ℤ) 0).obj vert2Geometric),
    0, 0, inferInstanceAs (CochainComplex.IsStrictlyGE
      ((HomologicalComplex.single _ (.up ℤ) 0).obj vert2Geometric) 0),
    inferInstanceAs (CochainComplex.IsStrictlyLE
      ((HomologicalComplex.single _ (.up ℤ) 0).obj vert2Geometric) 0)⟩

/-- `F(Vert₂)` in every degree `≥ 0`, zero differential: bounded below, not above. -/
def vert2Ray : CochainComplex (GeometricBimodule 1 1) ℤ where
  X i := if 0 ≤ i then vert2Geometric else ⟨ArcBimodule.zero 1 1, isGeometric_arcZero⟩
  d _ _ := 0

/-- Non-instance of `Kᵐₙ`: a complex non-zero in every degree `≥ 0` is not bounded. -/
theorem not_bounded_vert2Ray :
    ¬ ∃ a b, CochainComplex.IsStrictlyGE
      ((HomotopyCategory.quotient (GeometricBimodule 1 1) (.up ℤ)).obj vert2Ray).as a ∧
        CochainComplex.IsStrictlyLE
          ((HomotopyCategory.quotient (GeometricBimodule 1 1) (.up ℤ)).obj vert2Ray).as b := by
  rintro ⟨a, b, -, hb⟩
  haveI : vert2Ray.IsStrictlyLE b := hb
  have h := CochainComplex.isZero_of_isStrictlyLE (K := vert2Ray) b (|b| + 1) (by
    have := le_abs_self b; omega)
  have h0 : 0 ≤ |b| + 1 := by positivity
  simp only [vert2Ray, if_pos h0] at h
  exact not_isZero_vert2 h

/-- The multiplication `A ⊗_{H¹} A → A`, `v ⊗ w ↦ v w`, for a left action `l` by `coeff1`. -/
def mulTensor (l : ArcRing 1 →ₗ[ℤ] DualNumber ℤ →ₗ[ℤ] DualNumber ℤ)
    (hl : ∀ x w, l x w = coeff1 x * w) :
    BalancedTensor regularBimodule1.actRight l →ₗ[ℤ] DualNumber ℤ :=
  (balancedRel _ _).liftQ (TensorProduct.lift (LinearMap.mul ℤ _)) <|
    Submodule.span_le.2 fun t ht => by
      obtain ⟨v, x, w, rfl⟩ := ht
      change TensorProduct.lift (LinearMap.mul ℤ (DualNumber ℤ))
        ((v * coeff1 x) ⊗ₜ[ℤ] w - v ⊗ₜ[ℤ] l x w) = 0
      rw [map_sub, TensorProduct.lift.tmul, TensorProduct.lift.tmul, LinearMap.mul_apply',
        LinearMap.mul_apply', hl, mul_assoc, sub_self]

/-- `A ⊗_{H¹} A ≅ A` by multiplication, inverse `w ↦ 1 ⊗ w`. -/
def mulTensorEquiv (l : ArcRing 1 →ₗ[ℤ] DualNumber ℤ →ₗ[ℤ] DualNumber ℤ)
    (hl : ∀ x w, l x w = coeff1 x * w) :
    BalancedTensor regularBimodule1.actRight l ≃ₗ[ℤ] DualNumber ℤ :=
  LinearEquiv.ofLinearMap (mulTensor l hl)
    ((Submodule.mkQ _) ∘ₗ TensorProduct.mk ℤ (DualNumber ℤ) (DualNumber ℤ) 1)
    (LinearMap.ext fun w => by
      change TensorProduct.lift (LinearMap.mul ℤ (DualNumber ℤ)) ((1 : DualNumber ℤ) ⊗ₜ w) = w
      rw [TensorProduct.lift.tmul, LinearMap.mul_apply', one_mul])
    (LinearMap.ext fun q => by
      obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      induction t using TensorProduct.induction_on with
      | zero => simp only [Submodule.Quotient.mk_zero, map_zero]
      | tmul v w =>
        change Submodule.Quotient.mk ((1 : DualNumber ℤ) ⊗ₜ[ℤ]
          TensorProduct.lift (LinearMap.mul ℤ (DualNumber ℤ)) (v ⊗ₜ w)) =
            (Submodule.Quotient.mk (v ⊗ₜ[ℤ] w) : BalancedTensor regularBimodule1.actRight l)
        rw [TensorProduct.lift.tmul, LinearMap.mul_apply']
        have hv : regularBimodule1.actRight 1 (ι1 v) = v := by
          change 1 * coeff1 (ι1 v) = v
          rw [ι1_apply, coeff1_single, one_mul]
        have hw : l (ι1 v) w = v * w := by rw [hl, ι1_apply, coeff1_single]
        have h : (Submodule.Quotient.mk (regularBimodule1.actRight 1 (ι1 v) ⊗ₜ[ℤ] w) :
            BalancedTensor regularBimodule1.actRight l) =
              Submodule.Quotient.mk ((1 : DualNumber ℤ) ⊗ₜ[ℤ] l (ι1 v) w) :=
          (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨1, ι1 v, w, rfl⟩)
        rw [hv, hw] at h
        exact h.symm
      | add a b ha hb =>
        rw [Submodule.Quotient.mk_add, map_add, map_add, ha, hb])

theorem mulTensorEquiv_mk (l : ArcRing 1 →ₗ[ℤ] DualNumber ℤ →ₗ[ℤ] DualNumber ℤ)
    (hl : ∀ x w, l x w = coeff1 x * w) (v w : DualNumber ℤ) :
    mulTensorEquiv l hl (Submodule.Quotient.mk (v ⊗ₜ w)) = v * w := by
  change TensorProduct.lift (LinearMap.mul ℤ (DualNumber ℤ)) (v ⊗ₜ w) = v * w
  rw [TensorProduct.lift.tmul, LinearMap.mul_apply']

/-- `H¹ ⊗_{H¹} H¹ ≅ H¹` as `(1, 1)`-bimodules, by multiplication: the tensor product of the
regular bimodule `A` (`F(Vert₂)`, Khovanov p. 26) with itself, degrees adding. -/
theorem isTensor_regularBimodule1 :
    regularBimodule1.IsTensor regularBimodule1 regularBimodule1
      (mulTensorEquiv regularBimodule1.actLeft fun _ _ => rfl) where
  mem_grading i j v w hv hw := by
    exact ModuleSanity.mul_mem_grading (by ring) hv hw
  actLeft x v w := by
    exact mul_assoc (coeff1 x) v w
  actRight v w y := by
    exact (mul_assoc v w (coeff1 y)).symm

/-- `H¹ ⊗_{H¹} P ≅ P` for the regular module `P = H¹ = A`, by multiplication (Khovanov p. 26). -/
theorem isTensor_regularModule1 :
    ArcModule.IsTensor regularBimodule1 regularModule1 regularModule1
      (mulTensorEquiv regularModule1.act fun _ _ => rfl) where
  mem_grading i j v w hv hw := by
    exact ModuleSanity.mul_mem_grading (by ring) hv hw
  act x v w := by
    exact mul_assoc (coeff1 x) v w

/-- Non-degeneracy: `X ⊗ 1 ↦ X ≠ 0` in `H¹ ⊗_{H¹} H¹ ≅ H¹`. -/
theorem mulTensorEquiv_eps_ne_zero :
    mulTensorEquiv regularBimodule1.actLeft (fun _ _ => rfl)
      (Submodule.Quotient.mk (DualNumber.eps ⊗ₜ 1)) ≠ 0 := by
  rw [mulTensorEquiv_mk regularBimodule1.actLeft (fun _ _ => rfl), mul_one]
  exact fun h => by simpa only [DualNumber.snd_eps, TrivSqZeroExt.snd_zero, one_ne_zero]
      using congrArg TrivSqZeroExt.snd h

section Inhabitants

open Set Topology Real
open scoped ContDiff

/-- `A = ℤ[X]/(X²) ≅ ℤ²` by the coefficients of `1` (`false`) and `X` (`true`). -/
def dualEquivFun : DualNumber ℤ ≃ₗ[ℤ] (Bool → ℤ) where
  toFun a b := if b then a.snd else a.fst
  map_add' a a' := funext fun b => by cases b <;> simp only [Bool.false_eq_true, ↓reduceIte,
      TrivSqZeroExt.fst_add, Pi.add_apply, TrivSqZeroExt.snd_add]
  map_smul' r a := funext fun b => by cases b <;> simp only [Bool.false_eq_true, ↓reduceIte,
      zsmul_eq_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_intCast, Int.cast_eq, eq_intCast,
      Pi.smul_apply, TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_intCast, smul_zero,
      add_zero]
  invFun f := TrivSqZeroExt.inl (f false) + TrivSqZeroExt.inr (f true)
  left_inv a := by ext <;> simp only [Bool.false_eq_true, ↓reduceIte, DualNumber.inr_eq_smul_eps,
      zsmul_eq_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_mul,
      TrivSqZeroExt.fst_intCast, Int.cast_eq, DualNumber.fst_eps, mul_zero, add_zero,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_mul, DualNumber.snd_eps,
      mul_one, MulOpposite.op_zero, TrivSqZeroExt.snd_intCast, smul_zero,
      zero_add]
  right_inv f := funext fun b => by cases b <;> simp only [Bool.false_eq_true, ↓reduceIte,
      DualNumber.inr_eq_smul_eps, zsmul_eq_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_intCast, Int.cast_eq, DualNumber.fst_eps, mul_zero,
      add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_mul,
      DualNumber.snd_eps, mul_one, MulOpposite.op_zero, TrivSqZeroExt.snd_intCast,
      smul_zero, zero_add]

/-- The basis `1`, `X` of `A`. -/
def dualBasis : Module.Basis Bool ℤ (DualNumber ℤ) := Module.Basis.ofEquivFun dualEquivFun

theorem dualBasis_false : dualBasis false = 1 := by
  ext <;> simp only [dualBasis, dualEquivFun, DualNumber.inr_eq_smul_eps, zsmul_eq_mul,
      Module.Basis.coe_ofEquivFun, LinearEquiv.symm_mk, LinearMap.coe_mk, AddHom.coe_mk,
      LinearEquiv.coe_mk, Pi.single_eq_same, TrivSqZeroExt.inl_one, ne_eq, Bool.true_eq_false,
      not_false_eq_true, Pi.single_eq_of_ne, Int.cast_zero, zero_mul, add_zero,
      TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one]

theorem dualBasis_true : dualBasis true = DualNumber.eps := by
  ext <;> simp only [dualBasis, dualEquivFun, DualNumber.inr_eq_smul_eps, zsmul_eq_mul,
      Module.Basis.coe_ofEquivFun, LinearEquiv.symm_mk, LinearMap.coe_mk, AddHom.coe_mk,
      LinearEquiv.coe_mk, ne_eq, Bool.false_eq_true, not_false_eq_true, Pi.single_eq_of_ne,
      TrivSqZeroExt.inl_zero, Pi.single_eq_same, Int.cast_one, one_mul, zero_add,
      DualNumber.fst_eps, DualNumber.snd_eps]

/-- The degree `∑ᵢ ±1` of the basis tensor `⨂ᵢ (1 or X)`. -/
def bdeg {ι : Type*} [Fintype ι] (p : ι → Bool) : ℤ := ∑ i, if p i then -1 else 1

/-- The tensor basis of `A^{⊗ι}`. -/
def tBasis (ι : Type*) [Fintype ι] : Module.Basis (ι → Bool) ℤ (⨂[ℤ] _ : ι, DualNumber ℤ) :=
  _root_.Basis.piTensorProduct fun _ => dualBasis

theorem tBasis_apply {ι : Type*} [Fintype ι] (p : ι → Bool) :
    tBasis ι p = ⨂ₜ[ℤ] i, dualBasis (p i) :=
  _root_.Basis.piTensorProduct_apply _ _

theorem dualBasis_mem (b : Bool) :
    dualBasis b ∈ Khovanov.grading ℤ (if b then -1 else 1) := by
  cases b
  · simp only [grading, Bool.false_eq_true, ↓reduceIte, dualBasis_false,
      Submodule.mem_span_singleton_self]
  · simp only [grading, ↓reduceIte, Int.reduceNeg, reduceCtorEq, dualBasis_true,
      Submodule.mem_span_singleton_self]

theorem eq_zero_or_smul_of_mem {d : ℤ} {w : DualNumber ℤ} (hw : w ∈ Khovanov.grading ℤ d) :
    w = 0 ∨ ∃ b : Bool, ∃ c : ℤ, (if b then -1 else 1) = d ∧ w = c • dualBasis b := by
  unfold Khovanov.grading at hw
  split_ifs at hw with h1 h2
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    exact Or.inr ⟨false, c, by simp only [Bool.false_eq_true, ↓reduceIte, h1]
        , by rw [dualBasis_false]⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    exact Or.inr ⟨true, c, by simp only [↓reduceIte, Int.reduceNeg, h2], by rw [dualBasis_true]⟩
  · exact Or.inl ((Submodule.mem_bot ℤ).1 hw)

theorem tensorGrading_eq (ι : Type*) [Fintype ι] (j : ℤ) :
    tensorGrading ℤ ι j = Submodule.span ℤ (tBasis ι '' {p | bdeg p = j}) := by
  classical
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨w, d, hw, hs, rfl⟩
    by_cases h0 : ∃ i, w i = 0
    · obtain ⟨i, hi⟩ := h0
      rw [(PiTensorProduct.tprod ℤ).map_coord_zero i hi]
      exact zero_mem _
    · simp only [not_exists] at h0
      have h : ∀ i, ∃ b : Bool, ∃ c : ℤ, (if b then -1 else 1) = d i ∧ w i = c • dualBasis b :=
        fun i => (eq_zero_or_smul_of_mem (hw i)).resolve_left (h0 i)
      choose b c hb hc using h
      have hw' : w = fun i => c i • dualBasis (b i) := funext hc
      subst hw'
      rw [(PiTensorProduct.tprod ℤ).map_smul_univ, ← tBasis_apply]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, ?_, rfl⟩)
      simp only [mem_ofPred_eq, bdeg, hb, hs]
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨p, hp, rfl⟩
    exact Submodule.subset_span ⟨fun i => dualBasis (p i), fun i => if p i then -1 else 1,
      fun i => dualBasis_mem (p i), hp, tBasis_apply p⟩

/-- The grading of `A^{⊗ι}` is a direct sum decomposition (the tensor basis is homogeneous). -/
theorem isInternal_tensorGrading (ι : Type*) [Fintype ι] :
    DirectSum.IsInternal (tensorGrading ℤ ι) := by
  have hG : tensorGrading ℤ ι = fun j => Submodule.span ℤ (tBasis ι '' {p | bdeg p = j}) :=
    funext (tensorGrading_eq ι)
  rw [hG, DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨iSupIndep_def.2 fun j => Submodule.disjoint_def.2 fun m hm hm' => ?_, ?_⟩
  · have hle : (⨆ k, ⨆ (_ : k ≠ j), Submodule.span ℤ (tBasis ι '' {p | bdeg p = k})) ≤
        Submodule.span ℤ (tBasis ι '' {p | bdeg p ≠ j}) :=
      iSup₂_le fun k hk => Submodule.span_mono (image_mono fun p hp => by
        simp only [mem_ofPred_eq] at hp ⊢; rw [hp]; exact hk)
    have h1 := (tBasis ι).mem_span_image.1 hm
    have h2 := (tBasis ι).mem_span_image.1 (hle hm')
    have h3 : (tBasis ι).repr m = 0 := Finsupp.support_eq_empty.1
      (Finset.eq_empty_of_forall_notMem fun p hp => h2 hp (h1 hp))
    simpa only [LinearEquiv.symm_apply_apply, Module.Basis.repr_symm_apply, map_zero]
        using congrArg (tBasis ι).repr.symm h3
  · refine eq_top_iff.2 ?_
    rw [← (tBasis ι).span_eq]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨p, rfl⟩
    exact Submodule.mem_iSup_of_mem (bdeg p) (Submodule.subset_span ⟨p, rfl, rfl⟩)

section Zero

open scoped Classical

/-- `F(a)` of a flat `(0, 0)`-tangle is its one summand `F(W(∅)a∅) = A^{⊗k}`. -/
def summandEquiv (a : FlatTangle 0 0) :
    (⨂[ℤ] _ : SIdx a, DualNumber ℤ) ≃ₗ[ℤ] DiagramBimodule a :=
  LinearEquiv.ofLinearMap
    (DirectSum.lof ℤ _ (fun p : CrossinglessMatching 0 × CrossinglessMatching 0 =>
        DiagramBimodule.Summand a p.1 p.2) (noArcs, noArcs))
    (DirectSum.component ℤ _ (fun p : CrossinglessMatching 0 × CrossinglessMatching 0 =>
        DiagramBimodule.Summand a p.1 p.2) (noArcs, noArcs))
    (DirectSum.linearMap_ext ℤ fun p => by
      obtain rfl : p = (noArcs, noArcs) := Subsingleton.elim _ _
      ext x
      simp only [Nat.mul_zero, LinearMap.compMultilinearMap_apply, LinearMap.coe_comp,
          Function.comp_apply, DirectSum.component.lof_self, LinearMap.id_comp])
    (by ext; simp only [Nat.mul_zero, DirectSum.component_comp_lof_same,
        LinearMap.id_compMultilinearMap])

theorem grading_zero (a : FlatTangle 0 0) (j : ℤ) :
    DiagramBimodule.grading a j =
      (tensorGrading ℤ (SIdx a) (0 - j)).map (summandEquiv a).toLinearMap := by
  rw [DiagramBimodule.grading, iSup_unique]
  rfl

theorem isInternal_grading_zero (a : FlatTangle 0 0) :
    DirectSum.IsInternal (DiagramBimodule.grading a) := by
  have h0 := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1
    (isInternal_tensorGrading (SIdx a))
  have h1 : DirectSum.IsInternal fun j => tensorGrading ℤ (SIdx a) (0 - j) := by
    refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
      ⟨h0.1.comp (Equiv.subLeft (0 : ℤ)).injective, ?_⟩
    rw [← h0.2]
    exact (Equiv.subLeft (0 : ℤ)).iSup_comp (g := tensorGrading ℤ (SIdx a))
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at h1
  have h2 : DirectSum.IsInternal fun j =>
      (tensorGrading ℤ (SIdx a) (0 - j)).map (summandEquiv a).toLinearMap :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top (R := ℤ)
      (M := DiagramBimodule a) _).2
      ⟨h1.1.map_orderIso (Submodule.orderIsoMapComap (summandEquiv a)), by
        rw [← Submodule.map_iSup, h1.2, Submodule.map_top, LinearEquiv.range]⟩
  simp only [← grading_zero] at h2
  exact h2

theorem smul_mem_of_arcZero {a : FlatTangle 0 0} {i j : ℤ} {x : ArcRing 0}
    {v : DiagramBimodule a} (hx : x ∈ arcRingGrading 0 i) (hv : v ∈ DiagramBimodule.grading a j) :
    arcZeroEquiv x • v ∈ DiagramBimodule.grading a (i + j) := by
  rw [arcRingGrading_zero_eq, Submodule.mem_map_equiv, LinearEquiv.symm_symm] at hx
  by_cases hi : i = 0
  · subst hi; rw [zero_add]; exact Submodule.smul_mem _ _ hv
  · rw [degZero, if_neg hi, Submodule.mem_bot] at hx
    rw [hx, zero_smul]; exact zero_mem _

/-- `F(a)` of every flat `(0, 0)`-tangle is a graded `(H⁰, H⁰)`-bimodule: `H⁰ = ℤ` acts by
scalars and the grading of `A^{⊗k}` is a direct sum decomposition. -/
theorem isArcBimodule_zero (a : FlatTangle 0 0) : DiagramBimodule.IsArcBimodule a where
  isInternal := isInternal_grading_zero a
  actLeft_mul x y v := by
    rw [actLeft_zero, actLeft_zero, actLeft_zero, mul_arcZero, LinearEquiv.apply_symm_apply,
      mul_smul]
  actLeft_one v := by rw [actLeft_zero, one_arcZero, LinearEquiv.apply_symm_apply, one_smul]
  actRight_mul v x y := by
    rw [actRight_zero, actRight_zero, actRight_zero, mul_arcZero, LinearEquiv.apply_symm_apply,
      mul_smul]
    exact smul_comm _ _ _
  actRight_one v := by rw [actRight_zero, one_arcZero, LinearEquiv.apply_symm_apply, one_smul]
  act_comm x v y := by
    rw [actLeft_zero, actRight_zero, actRight_zero, actLeft_zero, smul_comm]
  actLeft_mem i j x v hx hv := by rw [actLeft_zero]; exact smul_mem_of_arcZero hx hv
  actRight_mem i j v y hv hy := by
    rw [actRight_zero, add_comm]; exact smul_mem_of_arcZero hy hv

/-- Khovanov's saddle map `F(a) → F(b)` at the disc `K` (`saddleLinear` on the one summand). -/
def saddleMap (K : Set (ℝ × ℝ)) (a b : FlatTangle 0 0) :
    DiagramBimodule a →ₗ[ℤ] DiagramBimodule b :=
  (summandEquiv b).toLinearMap ∘ₗ saddleLinear K a b ∘ₗ (summandEquiv a).symm.toLinearMap

theorem saddleMap_mem (K : Set (ℝ × ℝ)) (a b : FlatTangle 0 0) {j : ℤ} {v : DiagramBimodule a}
    (hv : v ∈ DiagramBimodule.grading a j) :
    saddleMap K a b v ∈ DiagramBimodule.grading b (j + 1) := by
  rw [grading_zero] at hv ⊢
  obtain ⟨w, hw, rfl⟩ := hv
  have h' := saddleLinear_mem K a b hw
  rw [show (0 : ℤ) - j - 1 = 0 - (j + 1) by ring] at h'
  refine ⟨_, h', ?_⟩
  simp only [LinearEquiv.coe_coe, saddleMap, Nat.mul_zero, LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.symm_apply_apply]

theorem saddleMap_smul (K : Set (ℝ × ℝ)) (a b : FlatTangle 0 0) (r : ℤ) (v : DiagramBimodule a) :
    saddleMap K a b (r • v) = r • saddleMap K a b v := map_smul _ _ _

end Zero

/-- `t ↦ (c + cos 2πt / 4, 1/2 + sin 2πt / 4)`. -/
def circLoop (c : ℝ) (t : ℝ) : ℝ × ℝ := (c + cos (2 * π * t) / 4, 1 / 2 + sin (2 * π * t) / 4)

theorem continuous_circLoop (c : ℝ) : Continuous (circLoop c) := by
  unfold circLoop; fun_prop

theorem contDiff_circLoop (c : ℝ) : ContDiff ℝ ∞ (circLoop c) := by
  unfold circLoop; fun_prop

theorem periodic_circLoop (c : ℝ) : Function.Periodic (circLoop c) 1 := fun t => by
  simp only [circLoop, mul_add, mul_one, cos_add_two_pi, sin_add_two_pi]

theorem immersion_circLoop (c s : ℝ) :
    deriv (fun s => (circLoop c s).1) s ≠ 0 ∨ deriv (fun s => (circLoop c s).2) s ≠ 0 := by
  have h1 : deriv (fun s => (circLoop c s).1) s = -sin (2 * π * s) * (2 * π * 1) / 4 :=
    ((((hasDerivAt_cos _).comp s ((hasDerivAt_id s).const_mul (2 * π))).div_const 4).const_add
      c).deriv
  have h2 : deriv (fun s => (circLoop c s).2) s = cos (2 * π * s) * (2 * π * 1) / 4 :=
    ((((hasDerivAt_sin _).comp s ((hasDerivAt_id s).const_mul (2 * π))).div_const 4).const_add
      (1 / 2)).deriv
  rw [h1, h2]
  by_contra hc
  rw [not_or, not_not, not_not] at hc
  have hs : sin (2 * π * s) * π = 0 := by linarith [hc.1]
  have hc' : cos (2 * π * s) * π = 0 := by linarith [hc.2]
  have hs0 := (mul_eq_zero.1 hs).resolve_right pi_ne_zero
  have hc0 := (mul_eq_zero.1 hc').resolve_right pi_ne_zero
  have := sin_sq_add_cos_sq (2 * π * s)
  rw [hs0, hc0] at this
  norm_num at this

theorem fst_circLoop_mem (c t : ℝ) : (circLoop c t).1 ∈ Icc (c - 1 / 4) (c + 1 / 4) := by
  simp only [circLoop, mem_Icc]
  constructor <;> linarith [neg_one_le_cos (2 * π * t), cos_le_one (2 * π * t)]

/-- Equal points on the same circle come from parameters differing by an integer. -/
theorem circLoop_inj {c c' s s' : ℝ} (h : circLoop c s = circLoop c' s') (hc : c = c') :
    ∃ k : ℤ, s' = s + k := by
  subst hc
  have hcs : cos (2 * π * s') = cos (2 * π * s) := by
    have := congrArg Prod.fst h; simp only [circLoop] at this; linarith
  have hsn : sin (2 * π * s') = sin (2 * π * s) := by
    have := congrArg Prod.snd h; simp only [circLoop] at this; linarith
  have he : Complex.exp (↑(2 * π * s') * Complex.I) = Complex.exp (↑(2 * π * s) * Complex.I) := by
    apply Complex.ext <;>
      simp only [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hcs, hsn]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  refine ⟨k, ?_⟩
  have him := congrArg Complex.im hk
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.mul_im, Complex.mul_re,
      Complex.re_ofNat, Complex.ofReal_re, Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero,
      zero_mul, add_zero, Complex.I_im, mul_one, Complex.I_re, Complex.add_im, Complex.intCast_re,
      Complex.intCast_im, sub_self] at him
  have : (s' - (s + k)) * π = 0 := by linarith
  linarith [(mul_eq_zero.1 this).resolve_right pi_ne_zero]

theorem snd_circLoop_mem (c t : ℝ) : (circLoop c t).2 ∈ Ioo (0 : ℝ) 1 := by
  simp only [circLoop, mem_Ioo]
  constructor <;> linarith [neg_one_le_sin (2 * π * t), sin_le_one (2 * π * t)]

/-- The circle about `(c, 1/2)` lies in the open disc of radius `1` about `(1/2, 1/2)` when
`|c - 1/2| ≤ 1/2`. -/
theorem circLoop_mem_disc {c : ℝ} (hc : |c - 1 / 2| ≤ 1 / 2) (t : ℝ) :
    (circLoop c t).1 ^ 2 - (circLoop c t).1 + (circLoop c t).2 ^ 2 - (circLoop c t).2 + 1 / 2
      < 1 := by
  have h := sin_sq_add_cos_sq (2 * π * t)
  have h1 := abs_le.1 hc
  have hcos := abs_le.1 (abs_cos_le_one (2 * π * t))
  simp only [circLoop]
  nlinarith [mul_le_mul_of_nonneg_left hcos.2 (by linarith : (0 : ℝ) ≤ c - 1 / 2 + 1 / 2),
    mul_le_mul_of_nonneg_left hcos.2 (by linarith : (0 : ℝ) ≤ 1 / 2 - (c - 1 / 2))]

theorem notMem_markedPoints_zero {x : ℝ × ℝ} : x ∉ FlatTangle.markedPoints 0 0 := by
  rintro ⟨k, h⟩; rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> omega

/-- `k` circles of radius `1/4` at height `1/2` about the centres `(c j, 1/2)`, at least `1`
apart: a parametrised flat `(0, 0)`-tangle. -/
def circlesEmbedding (k : ℕ) (c : Fin k → ℝ) (hc : ∀ j j', |c j - c j'| < 1 → j = j') :
    FlatTangleEmbedding 0 0 where
  nA := 0
  nL := k
  arc := fun i => i.elim0
  loop j := circLoop (c j)
  smooth_arc := fun i => i.elim0
  smooth_loop j := contDiff_circLoop _
  periodic j := periodic_circLoop _
  immersion_arc := fun i => i.elim0
  immersion_loop j s := immersion_circLoop _ s
  arc_inj := fun i => i.elim0
  loop_inj j j' s s' h := by
    have hj : j = j' := hc j j' (by
      have h1 := fst_circLoop_mem (c j) s
      have h2 := fst_circLoop_mem (c j') s'
      rw [h] at h1
      rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
    subst hj
    exact ⟨rfl, circLoop_inj h rfl⟩
  arc_ne_loop := fun i => i.elim0
  arc_mem := fun i => i.elim0
  loop_mem _ s := snd_circLoop_mem _ s
  ends x := ⟨fun h => absurd h notMem_markedPoints_zero, fun ⟨i, _⟩ => i.elim0⟩
  vertical := fun i => i.elim0

theorem circlesEmbedding_image (k : ℕ) (c : Fin k → ℝ) (hc) :
    (circlesEmbedding k c hc).image = ⋃ j, range (circLoop (c j)) := by
  simp only [FlatTangleEmbedding.image, circlesEmbedding, iUnion_of_empty, empty_union]

/-- The `0`-resolution `D(∅)` of the kink: the circles about `(0, 1/2)` and `(1, 1/2)`. -/
def twoCircles : FlatTangle 0 0 :=
  let p := circlesEmbedding 2 (fun j => (j : ℝ)) fun j j' h => by
    fin_cases j <;> fin_cases j' <;> first | rfl | norm_num at h
  ⟨p.image, p, rfl⟩

/-- The `1`-resolution `D({a})` of the kink: the circle about `(1/2, 1/2)`. -/
def oneCircle : FlatTangle 0 0 :=
  let p := circlesEmbedding 1 (fun _ => 1 / 2) fun j j' _ => Subsingleton.elim j j'
  ⟨p.image, p, rfl⟩

theorem twoCircles_carrier :
    twoCircles.carrier = range (circLoop 0) ∪ range (circLoop 1) := by
  simp only [twoCircles, circlesEmbedding_image]
  ext x; simp only [mem_iUnion, mem_range, Fin.exists_fin_two, Fin.isValue, Fin.coe_ofNat_eq_mod,
      Nat.zero_mod, CharP.cast_eq_zero, Nat.mod_succ, Nat.cast_one, mem_union]

theorem oneCircle_carrier : oneCircle.carrier = range (circLoop (1 / 2)) := by
  simp only [oneCircle, circlesEmbedding_image]
  ext x; simp only [one_div, mem_iUnion, mem_range, exists_const]

/-- The kink diagram's resolutions: `D(∅)` two circles, `D({a})` one circle. -/
def kinkRes (T : Finset (Fin 1)) : FlatTangle 0 0 := if T = ∅ then twoCircles else oneCircle

/-- The disc of radius `1` about `(1/2, 1/2)` containing the crossing and both resolutions. -/
def kinkDisc : Set (ℝ × ℝ) := {x | x.1 ^ 2 - x.1 + x.2 ^ 2 - x.2 + 1 / 2 < 1}

/-- `F(D(T)){-|T|}` as a graded `(0, 0)`-bimodule. -/
abbrev kinkBimodule (T : Finset (Fin 1)) : ArcBimodule 0 0 :=
  (ArcBimodule.shift (-(T.card : ℤ))).obj
    (DiagramBimodule.toArcBimodule (kinkRes T) (isArcBimodule_zero _))

/-- `V_D(T) = F(D(T)){-|T|}` through the one-summand sum, `e` the identity. -/
theorem isDiagramSum_kink (T : Finset (Fin 1)) :
    (kinkBimodule T).IsDiagramSum (fun _ : Fin 1 => kinkRes T) (fun _ => -(T.card : ℤ))
      (LinearEquiv.funUnique (Fin 1) ℤ (DiagramBimodule (kinkRes T))).symm where
  mem_grading_iff _ _ := ⟨fun h _ => h, fun h => h 0⟩
  actLeft _ _ _ := rfl
  actRight _ _ _ := rfl

/-- The vertex `V_D(T)` of the cube, an object of `S⁰₀`. -/
abbrev kinkVertex (T : Finset (Fin 1)) : GeometricBimodule 0 0 :=
  ⟨kinkBimodule T, ⟨1, _, _, _, isDiagramSum_kink T⟩⟩

/-- The edge `V_D(T) → V_D(T')` for `|T'| = |T| + 1`: the saddle map at `kinkDisc`. -/
def kinkEdge (T T' : Finset (Fin 1)) (h : (T'.card : ℤ) = T.card + 1) :
    kinkVertex T ⟶ kinkVertex T' :=
  ObjectProperty.homMk ⟨saddleMap kinkDisc (kinkRes T) (kinkRes T'),
    fun x (v : DiagramBimodule (kinkRes T)) => by
      change saddleMap _ _ _ (DiagramBimodule.actLeft _ x v) =
        DiagramBimodule.actLeft _ x (saddleMap _ _ _ v)
      rw [actLeft_zero, actLeft_zero, map_smul],
    fun (v : DiagramBimodule (kinkRes T)) y => by
      change saddleMap _ _ _ (DiagramBimodule.actRight _ v y) =
        DiagramBimodule.actRight _ (saddleMap _ _ _ v) y
      rw [actRight_zero, actRight_zero, map_smul],
    fun j v hv => by
      change saddleMap _ _ _ v ∈ DiagramBimodule.grading _ (j - -(T'.card : ℤ))
      rw [h, show j - -((T.card : ℤ) + 1) = j - -(T.card : ℤ) + 1 by ring]
      exact saddleMap_mem _ _ _ hv⟩

theorem card_succ_of_lt {T T' : Finset (Fin 1)} (hle : T ≤ T') (hne : T ≠ T') :
    (T'.card : ℤ) = T.card + 1 := by
  have h1 := Finset.card_lt_card (lt_of_le_of_ne hle hne)
  have h2 := Finset.card_le_univ T'
  simp only [Fintype.card_fin] at h2
  omega

/-- The commutative cube `V_D` of the kink: `F(D(∅)) → F(D({a})){-1}`. -/
def kinkCube : CommCube (Fin 1) (GeometricBimodule 0 0) where
  obj := kinkVertex
  map {T T'} f := if h : T = T' then eqToHom (congrArg kinkVertex h)
    else kinkEdge T T' (card_succ_of_lt (leOfHom f) h)
  map_id T := by simp only [↓reduceDIte, eqToHom_refl]
  map_comp {T T' T''} f g := by
    by_cases h1 : T = T'
    · subst h1; simp only [↓reduceDIte, eqToHom_refl, Category.id_comp]
    by_cases h2 : T' = T''
    · subst h2; simp only [↓reduceDIte, eqToHom_refl, Category.comp_id]
    exfalso
    have a1 := card_succ_of_lt (leOfHom f) h1
    have a2 := card_succ_of_lt (leOfHom g) h2
    have a3 := Finset.card_le_univ T''
    simp only [Fintype.card_fin] at a3
    omega

theorem numCircles_oneCircle : oneCircle.numCircles = 1 := by
  have hr : FlatTangle.discardCircles oneCircle.carrier = ∅ := by
    refine eq_empty_of_forall_notMem fun x ⟨_, y, hy, hy'⟩ => ?_
    have hyC := connectedComponentIn_subset _ _ hy
    rw [oneCircle_carrier] at hyC
    obtain ⟨t, rfl⟩ := hyC
    have := snd_circLoop_mem (1 / 2) t
    rcases hy' with h | h <;> rw [h] at this <;> simp only [mem_Ioo, lt_self_iff_false, zero_lt_one,
        and_true, and_false] at this
  rw [FlatTangle.numCircles, hr, sdiff_empty]
  have hc : _root_.IsConnected oneCircle.carrier := by
    rw [oneCircle_carrier]; exact isConnected_range (continuous_circLoop _)
  have : ConnectedSpace oneCircle.carrier := isConnected_iff_connectedSpace.1 hc
  have : Subsingleton (_root_.ConnectedComponents oneCircle.carrier) := ⟨fun a b => by
    obtain ⟨x, rfl⟩ := _root_.ConnectedComponents.surjective_coe a
    obtain ⟨y, rfl⟩ := _root_.ConnectedComponents.surjective_coe b
    exact _root_.ConnectedComponents.coe_eq_coe'.2
      (by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)⟩
  exact Nat.card_of_subsingleton (_root_.ConnectedComponents.mk ⟨_, (hc.nonempty).some_mem⟩)

theorem numCircles_emptyTangle : emptyTangle.numCircles = 0 := by
  by_contra h
  exact isEmptyElim (⟨0, Nat.pos_of_ne_zero h⟩ : Fin emptyTangle.numCircles)

/-- Resolutions for the degenerate tangency cube: `D(a)` a circle, every other the empty tangle. -/
def degRes (T : Finset (Fin 2)) : FlatTangle 0 0 := if T = {0} then oneCircle else emptyTangle

abbrev degVertex (T : Finset (Fin 2)) : GeometricBimodule 0 0 :=
  ⟨(ArcBimodule.shift (-(T.card : ℤ))).obj
    (DiagramBimodule.toArcBimodule (degRes T) (isArcBimodule_zero _)), ⟨1, _, _, _,
      { mem_grading_iff := fun _ _ => ⟨fun h _ => h, fun h => h 0⟩
        actLeft := fun _ _ _ => rfl
        actRight := fun _ _ _ => rfl :
          ArcBimodule.IsDiagramSum _ (fun _ : Fin 1 => degRes T) (fun _ => -(T.card : ℤ))
            (LinearEquiv.funUnique (Fin 1) ℤ (DiagramBimodule (degRes T))).symm }⟩⟩

/-- The cube with the vertices `degVertex` and every edge `0`. -/
def degCube : CommCube (Fin 2) (GeometricBimodule 0 0) where
  obj := degVertex
  map {T T'} _ := if h : T = T' then eqToHom (congrArg degVertex h) else 0
  map_id T := by simp only [↓reduceDIte, eqToHom_refl]
  map_comp {T T' T''} f g := by
    by_cases h1 : T = T'
    · subst h1; simp only [↓reduceDIte, eqToHom_refl, Category.id_comp]
    by_cases h2 : T' = T''
    · subst h2; simp only [↓reduceDIte, eqToHom_refl, Category.comp_id]
    have h3 : T ≠ T'' := fun h => h1 (le_antisymm (leOfHom f) (h ▸ leOfHom g))
    simp only [h3, ↓reduceDIte, h1, h2, comp_zero]

end Inhabitants

/-- A complex whose terms outside degree `0` are zero is `K⁰` in degree `0`. -/
def isoSingleOfIsZero {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]
    (K : CochainComplex C ℤ) {A : C} (φ : K.X 0 ≅ A) (hZ : ∀ i, i ≠ 0 → IsZero (K.X i)) :
    K ≅ (HomologicalComplex.single C (.up ℤ) 0).obj A where
  hom := HomologicalComplex.mkHomToSingle φ.hom fun i hi =>
    (hZ i (by simp only [ComplexShape.up_Rel] at hi; omega)).eq_of_src _ _
  inv := HomologicalComplex.mkHomFromSingle φ.inv fun k hk =>
    (hZ k (by simp only [ComplexShape.up_Rel] at hk; omega)).eq_of_tgt _ _
  hom_inv_id := by
    ext i
    by_cases hi : i = 0
    · subst hi
      simp only [HomologicalComplex.comp_f, HomologicalComplex.mkHomToSingle_f,
        HomologicalComplex.mkHomFromSingle_f, Category.assoc, Iso.inv_hom_id_assoc,
        Iso.hom_inv_id, HomologicalComplex.id_f]
    · exact (hZ i hi).eq_of_src _ _
  inv_hom_id := by
    ext
    simp only [HomologicalComplex.comp_f, HomologicalComplex.mkHomToSingle_f,
      HomologicalComplex.mkHomFromSingle_f, Category.assoc, Iso.inv_hom_id_assoc,
      Iso.hom_inv_id, HomologicalComplex.id_f]

/-- The `(ArcBimodule.shift 0)` of `M` is `M`. -/
def shiftZeroIso (M : ArcBimodule m n) {s : ℤ} (hs : s = 0) :
    (ArcBimodule.shift s).obj M ≅ M where
  hom := ⟨LinearMap.id, fun _ _ => rfl, fun _ _ => rfl, fun j v hv => by
    change v ∈ M.grading (j - s) at hv
    rwa [hs, sub_zero] at hv⟩
  inv := ⟨LinearMap.id, fun _ _ => rfl, fun _ _ => rfl, fun j v hv => by
    change v ∈ M.grading (j - s)
    rwa [hs, sub_zero]⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- `coeff1` is `arcEquiv`: both read off the one summand `_a(H¹)_a = A`. -/
theorem coeff1_eq_arcEquiv (x : ArcRing 1) : coeff1 x = arcEquiv x := by
  obtain ⟨a, rfl⟩ := arcEquiv.symm.surjective x
  rw [LinearEquiv.apply_symm_apply, arcEquiv_symm_apply]
  exact coeff1_single_tprod _

/-- `vert2Equiv` carries the left action of `H¹` on `F(Vert₂)` to multiplication. -/
theorem vert2Equiv_actLeft (x : ArcRing 1) (v : DiagramBimodule vert2) :
    vert2Equiv (DiagramBimodule.actLeft vert2 x v) = coeff1 x * vert2Equiv v := by
  rw [actLeft_vert2_eq, LinearEquiv.apply_symm_apply, coeff1_eq_arcEquiv]

/-- `vert2Equiv` carries the right action of `H¹` on `F(Vert₂)` to multiplication. -/
theorem vert2Equiv_actRight (v : DiagramBimodule vert2) (y : ArcRing 1) :
    vert2Equiv (DiagramBimodule.actRight vert2 v y) = vert2Equiv v * coeff1 y := by
  rw [actRight_vert2_eq, LinearEquiv.apply_symm_apply, coeff1_eq_arcEquiv]

/-- `vert2Equiv` carries the grading of `F(Vert₂)` to that of `H¹`. -/
theorem mem_grading_vert2_iff (j : ℤ) (v : DiagramBimodule vert2) :
    v ∈ DiagramBimodule.grading vert2 j ↔ vert2Equiv v ∈ gradingA j := by
  rw [grading_vert2, Submodule.mem_map_equiv, LinearEquiv.symm_symm]
  rfl

open Set Filter Topology in
/-- `(0, 1)` is tangent to `Vert₂` at each of its points (up or down the segment). -/
theorem vertical_mem_tangentConeAt_vert2 {p : ℝ × ℝ} (hp : p ∈ vert2.carrier) :
    ((0, 1) : ℝ × ℝ) ∈ tangentConeAt ℝ vert2.carrier p := by
  rcases hp with hp | hp
  · obtain ⟨i, s, ⟨hs0, hs1⟩, rfl⟩ := mem_iUnion.1 hp
    have key : ∀ c : ℝ, 0 ≤ s + c → s + c ≤ 1 →
        vert2Emb.arc i s + c • ((0, 1) : ℝ × ℝ) ∈ vert2.carrier := fun c h0 h1 =>
      Or.inl (mem_iUnion.2 ⟨i, s + c, ⟨h0, h1⟩, by
        ext <;> simp [vert2Emb]⟩)
    rcases le_or_gt s (1 / 2) with hs | hs
    · refine mem_tangentConeAt_of_add_smul_mem (l := 𝓝[>] (0 : ℝ)) (c := id)
        (tendsto_id.mono_right (nhdsGT_le_nhdsNE 0)) ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with c hc
      exact key c (by linarith [hc.1]) (by linarith [hc.2])
    · refine mem_tangentConeAt_of_add_smul_mem (l := 𝓝[<] (0 : ℝ)) (c := id)
        (tendsto_id.mono_right (nhdsLT_le_nhdsNE 0)) ?_
      filter_upwards [Ioo_mem_nhdsLT (show (-(1 / 2) : ℝ) < 0 by norm_num)] with c hc
      exact key c (by linarith [hc.1]) (by linarith [hc.2])
  · obtain ⟨j, -⟩ := mem_iUnion.1 hp
    exact j.elim0

/-- `ℤ/2` in degree `0` as a `(0, 0)`-bimodule, `H⁰ = ℤ` acting by scalars through `Tr`. -/
def zmod2Bimodule : ArcBimodule 0 0 where
  carrier := ZMod 2
  grading := degreeZero (ZMod 2)
  isInternal := isInternal_degreeZero (ZMod 2)
  actLeft := LinearMap.lsmul ℤ (ZMod 2) ∘ₗ Khovanov.arcRingTrace 0
  actRight := (LinearMap.lsmul ℤ (ZMod 2) ∘ₗ Khovanov.arcRingTrace 0).flip
  actLeft_mul x y v := by
    simp only [LinearMap.comp_apply, LinearMap.lsmul_apply, trace_mul, mul_smul]
  actLeft_one v := by
    simp only [LinearMap.comp_apply, LinearMap.lsmul_apply,
      (ArcAlgebra.Sanity.mul_zero_smul (comul ℤ) 1 1).2, trace_single_one, one_smul]
  actRight_mul v x y := by
    simp only [LinearMap.flip_apply, LinearMap.comp_apply, LinearMap.lsmul_apply, trace_mul,
      mul_comm (Khovanov.arcRingTrace 0 x), mul_smul]
  actRight_one v := by
    simp only [LinearMap.flip_apply, LinearMap.comp_apply, LinearMap.lsmul_apply,
      (ArcAlgebra.Sanity.mul_zero_smul (comul ℤ) 1 1).2, trace_single_one, one_smul]
  act_comm x v y := by
    simp only [LinearMap.flip_apply, LinearMap.comp_apply, LinearMap.lsmul_apply]
    exact smul_comm _ _ _
  actLeft_mem i j x v hx hv := by
    by_cases hi : i = 0
    · subst hi
      rw [zero_add]
      exact Submodule.smul_mem _ _ hv
    · rw [(arcRingGrading_zero.2 i hi), Submodule.mem_bot] at hx
      simp only [hx, map_zero, LinearMap.zero_apply, zero_mem]
  actRight_mem i j v y hv hy := by
    by_cases hj : j = 0
    · subst hj
      rw [add_zero]
      exact Submodule.smul_mem _ _ hv
    · rw [(arcRingGrading_zero.2 j hj), Submodule.mem_bot] at hy
      simp only [hy, map_zero, zero_mem]

open scoped Classical in
/-- Non-instance: `ℤ/2` in degree `0` is not geometric: every `F(a)`, `a` a flat `(0, 0)`-tangle,
is free over `ℤ` (`summandEquiv`, `tBasis`), so `⊕ᵢ F(aᵢ){sᵢ}` has no `2`-torsion. -/
theorem not_isGeometric_zmod2 : ¬ zmod2Bimodule.IsGeometric := by
  rintro ⟨r, a, s, e, -⟩
  have : ∀ i, Module.Free ℤ (DiagramBimodule (a i)) :=
    fun i => Module.Free.of_basis ((tBasis _).map (summandEquiv (a i)))
  let v : zmod2Bimodule.carrier := (1 : ZMod 2)
  have hv : (2 : ℤ) • v = 0 := show (2 : ℤ) • (1 : ZMod 2) = 0 by decide
  have h2 : (2 : ℤ) • e v = 0 := by rw [← e.map_smul, hv, map_zero]
  rcases smul_eq_zero.1 h2 with h | h
  · exact absurd h (by norm_num)
  · exact (show (1 : ZMod 2) ≠ 0 by decide) (e.map_eq_zero_iff.1 h)

/-- Test (`n = 1`): `H¹`, the regular `(1, 1)`-bimodule, is geometric, being `F(Vert₂){0}`
through `vert2Equiv`. -/
theorem isGeometric_regularBimodule1 : regularBimodule1.IsGeometric :=
  ⟨1, fun _ => vert2, fun _ => 0,
    vert2Equiv.symm.trans (LinearEquiv.funUnique (Fin 1) ℤ (DiagramBimodule vert2)).symm,
    ⟨fun j v => by
      change v ∈ gradingA j ↔ ∀ _ : Fin 1, vert2Equiv.symm v ∈ DiagramBimodule.grading vert2 (j - 0)
      rw [sub_zero, grading_vert2, Submodule.mem_map_equiv, LinearEquiv.symm_symm,
        LinearEquiv.apply_symm_apply]
      exact ⟨fun h _ => h, fun h => h 0⟩,
    fun x v _ => by
      change vert2Equiv.symm (coeff1 x * v) = DiagramBimodule.actLeft vert2 x (vert2Equiv.symm v)
      rw [actLeft_vert2_eq, LinearEquiv.apply_symm_apply, coeff1_eq_arcEquiv],
    fun v y _ => by
      change vert2Equiv.symm (v * coeff1 y) = DiagramBimodule.actRight vert2 (vert2Equiv.symm v) y
      rw [actRight_vert2_eq, LinearEquiv.apply_symm_apply, coeff1_eq_arcEquiv]⟩⟩

/-- `(1, 1)` lies in degree `0` of `H¹ × H¹` (componentwise grading). -/
theorem prod_one_one_mem :
    ((1 : DualNumber ℤ), (1 : DualNumber ℤ)) ∈ (regularBimodule1.prod regularBimodule1).grading 0 :=
  have h : (1 : DualNumber ℤ) ∈ gradingA 0 := by
    change (1 : DualNumber ℤ) ∈ Khovanov.grading ℤ (1 - 0)
    rw [sub_zero, dualGrading_one]
    exact Submodule.mem_span_singleton_self _
  Submodule.mem_prod.2 ⟨h, h⟩

/-- The first inclusion of `H¹ × H¹` sends `1` to `(1, 0)`. -/
theorem prodBicone_inl_one :
    (ArcBimodule.prodBicone regularBimodule1 regularBimodule1).inl.1 1 =
      ((1 : DualNumber ℤ), (0 : DualNumber ℤ)) := rfl

/-- The second projection of `F(Vert₂) × F(Vert₂)` in `S¹₁` sends `(1, 0)` to `0`. -/
theorem geometricProdBicone_snd :
    (GeometricBimodule.prodBicone vert2Geometric vert2Geometric).snd.hom.1
      (vert2Equiv.symm 1, 0) = 0 := rfl

/-- In `F(Vert₂){1}` (an object of `S¹₁`), `1` has degree `1`. -/
theorem shift_vert2_one_mem :
    (vert2Equiv.symm 1 : DiagramBimodule vert2) ∈
      ((GeometricBimodule.shift 1).obj vert2Geometric).obj.grading 1 := by
  change vert2Equiv.symm 1 ∈ DiagramBimodule.grading vert2 (1 - 1)
  rw [grading_vert2, Submodule.mem_map_equiv, LinearEquiv.symm_symm,
    LinearEquiv.apply_symm_apply, sub_self, sub_zero, dualGrading_one]
  exact Submodule.mem_span_singleton_self _

/-- Agreement: `{s}` on `Sᵐₙ` is `ObjectProperty.lift` of `{s}` on bimodules (not `{-s}`). -/
theorem shift_eq_lift (s : ℤ) :
    GeometricBimodule.shift (m := m) (n := n) s =
      ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ ArcBimodule.shift s)
        (fun M => ((GeometricBimodule.shift s).obj M).property) := rfl

/-- Characterisation: the 1-cell `f ≫ g` of `GB` is `g ⊗_{Hᵐ} f`. -/
theorem gb_comp_balancedTensor (G : GeometricBimoduleBicategory)
    {n m k : FlatTangle.TwoCategory.Obj} (f : letI := G.bicategory; n ⟶ m)
    (g : letI := G.bicategory; m ⟶ k) :
    letI := G.bicategory
    ∃ e : BalancedTensor ((G.homEquiv m k).functor.obj g).obj.actRight
        ((G.homEquiv n m).functor.obj f).obj.actLeft ≃ₗ[ℤ]
          ((G.homEquiv n k).functor.obj (f ≫ g)).obj.carrier,
      ∀ i j v w, v ∈ ((G.homEquiv m k).functor.obj g).obj.grading i →
        w ∈ ((G.homEquiv n m).functor.obj f).obj.grading j →
          e (Submodule.Quotient.mk (v ⊗ₜ w)) ∈
            ((G.homEquiv n k).functor.obj (f ≫ g)).obj.grading (i + j) := by
  letI := G.bicategory
  rw [G.comp f g]
  exact ⟨G.tensor.bimoduleEquiv _ _, (G.tensor.isTensor _ _).mem_grading⟩

/-- Characterisation: whiskering `𝟙 f` by `g`: one representative of `𝟙 f ▷ g` has every
diagonal entry `gⁱ ⊗ fʲ → gⁱ ⊗ fʲ` the identity and every other entry `0`. -/
theorem hb_whiskerRight_id_entry (H : HomotopyBicategory) {n m k : FlatTangle.TwoCategory.Obj}
    (f : letI := H.bicategory; n ⟶ m) (g : letI := H.bicategory; m ⟶ k) :
    letI := H.bicategory
    ∃ ψ : ((H.homEquiv n k).functor.obj (f ≫ g)).obj.as ⟶
        ((H.homEquiv n k).functor.obj (f ≫ g)).obj.as,
      (HomotopyCategory.quotient _ _).map ψ = ((H.homEquiv n k).functor.map (𝟙 f ▷ g)).hom ∧
      (∀ i j : ℤ, (H.compBicone f g (i + j)).ι ⟨(i, j), rfl⟩ ≫ eqToHom (H.comp_X f g (i + j)) ≫
        ψ.f (i + j) ≫ eqToHom (H.comp_X f g (i + j)).symm ≫
          (H.compBicone f g (i + j)).π ⟨(i, j), rfl⟩ = 𝟙 _) ∧
      ∀ (i j : ℤ) (l : {l : ℤ × ℤ // l.1 + l.2 = i + j}), l.1 ≠ (i, j) →
        (H.compBicone f g (i + j)).ι ⟨(i, j), rfl⟩ ≫ eqToHom (H.comp_X f g (i + j)) ≫
          ψ.f (i + j) ≫ eqToHom (H.comp_X f g (i + j)).symm ≫ (H.compBicone f g (i + j)).π l =
            0 := by
  letI := H.bicategory
  obtain ⟨ψ, hψ, h, h'⟩ := H.whiskerRight (𝟙 f) g (𝟙 _) (by
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]; rfl)
  exact ⟨ψ, hψ, fun i j => by rw [h i j, HomologicalComplex.id_f, CategoryTheory.Functor.map_id],
    h'⟩

/-- Characterisation (the sign of the total complex): the entry `M¹ ⊗ Nʲ → M¹ ⊗ Nʲ⁺¹` of the
differential of `M ⊗ N` is `-(1 ⊗ d_N)`. -/
theorem kt_d_right_one (T : GeometricHomotopyCategory.TensorBifunctors)
    (M : GeometricHomotopyCategory m n) (N : ArcHomotopyCategory n) (j : ℤ) :
    (T.bicone M N (1 + j)).ι ⟨(1, j), rfl⟩ ≫ eqToHom (T.module_X M N (1 + j)) ≫
        ((T.module.obj M).obj N).obj.as.d (1 + j) (1 + (j + 1)) ≫
          eqToHom (T.module_X M N (1 + (j + 1))).symm ≫
            (T.bicone M N (1 + (j + 1))).π ⟨(1, j + 1), rfl⟩ =
      -(T.tensor.module.obj (M.obj.as.X 1)).map (N.obj.as.d j (j + 1)) := by
  rw [T.d_right M N 1 j, Int.negOnePow_one, Units.neg_smul, one_smul]

/-- Characterisation (the action on morphisms in the first variable): for `φ` representing
`η : M ⟶ M'`, some representative of `η ⊗ 1_N` sends `v ⊗ w ∈ Mⁱ ⊗ Nʲ` to `φⁱ v ⊗ w ∈ M'ⁱ ⊗ Nʲ`
(a zero or sign-twisted action fails). -/
theorem kt_map_left_tmul (T : GeometricHomotopyCategory.TensorBifunctors)
    {M M' : GeometricHomotopyCategory m n} (η : M ⟶ M') (N : ArcHomotopyCategory n)
    (φ : M.obj.as ⟶ M'.obj.as) (hφ : (HomotopyCategory.quotient _ _).map φ = η.hom) :
    ∃ ψ : ((T.module.obj M).obj N).obj.as ⟶ ((T.module.obj M').obj N).obj.as,
      (HomotopyCategory.quotient _ _).map ψ = ((T.module.map η).app N).hom ∧
      ∀ (i j : ℤ) (v : (M.obj.as.X i).obj.carrier) (w : (N.obj.as.X j).carrier),
        ((T.bicone M N (i + j)).ι ⟨(i, j), rfl⟩ ≫ eqToHom (T.module_X M N (i + j)) ≫
          ψ.f (i + j) ≫ eqToHom (T.module_X M' N (i + j)).symm ≫
            (T.bicone M' N (i + j)).π ⟨(i, j), rfl⟩).1
              (T.tensor.moduleEquiv _ _ (Submodule.Quotient.mk (v ⊗ₜ w))) =
          T.tensor.moduleEquiv _ _ (Submodule.Quotient.mk ((φ.f i).hom.1 v ⊗ₜ w)) := by
  obtain ⟨ψ, hψ, h, -⟩ := T.map_left η N φ hφ
  refine ⟨ψ, hψ, fun i j v w => ?_⟩
  rw [h i j]
  have := T.tensor.map_tmul_module (φ.f i) (𝟙 (N.obj.as.X j)) v w
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at this
  exact this

/-- Characterisation (the action on morphisms in the second variable): for `ψ'` representing
`θ : N ⟶ N'`, some representative of `1_M ⊗ θ` sends `v ⊗ w ∈ Mⁱ ⊗ Nʲ` to `v ⊗ ψ'ʲ w ∈ Mⁱ ⊗ N'ʲ`
(a zero or sign-twisted action fails). -/
theorem kt_map_right_tmul (T : GeometricHomotopyCategory.TensorBifunctors)
    (M : GeometricHomotopyCategory m n) {N N' : ArcHomotopyCategory n} (θ : N ⟶ N')
    (ψ' : N.obj.as ⟶ N'.obj.as) (hψ' : (HomotopyCategory.quotient _ _).map ψ' = θ.hom) :
    ∃ ψ : ((T.module.obj M).obj N).obj.as ⟶ ((T.module.obj M).obj N').obj.as,
      (HomotopyCategory.quotient _ _).map ψ = ((T.module.obj M).map θ).hom ∧
      ∀ (i j : ℤ) (v : (M.obj.as.X i).obj.carrier) (w : (N.obj.as.X j).carrier),
        ((T.bicone M N (i + j)).ι ⟨(i, j), rfl⟩ ≫ eqToHom (T.module_X M N (i + j)) ≫
          ψ.f (i + j) ≫ eqToHom (T.module_X M N' (i + j)).symm ≫
            (T.bicone M N' (i + j)).π ⟨(i, j), rfl⟩).1
              (T.tensor.moduleEquiv _ _ (Submodule.Quotient.mk (v ⊗ₜ w))) =
          T.tensor.moduleEquiv _ _ (Submodule.Quotient.mk (v ⊗ₜ (ψ'.f j).1 w)) := by
  obtain ⟨ψ, hψ, h, -⟩ := T.map_right M θ ψ' hψ'
  refine ⟨ψ, hψ, fun i j v w => ?_⟩
  rw [h i j]
  have := T.tensor.map_tmul_module (𝟙 (M.obj.as.X i)) (ψ'.f j) v w
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at this
  exact this

/-- Characterisation: `ψ₁` is full. -/
instance : (projInclusion n).Full where
  map_surjective f :=
    ⟨ObjectProperty.homMk (((ObjectProperty.ι _).mapHomotopyCategory _).preimage f.hom), by
      ext
      exact ((ObjectProperty.ι _).mapHomotopyCategory _).map_preimage f.hom⟩

/-- Characterisation: `ψ₁` is faithful. -/
instance : (projInclusion n).Faithful where
  map_injective h := by
    ext
    exact ((ObjectProperty.ι _).mapHomotopyCategory _).map_injective
      ((ObjectProperty.ι _).congr_map h)

/-- Characterisation: `ψ₁` is fully faithful. -/
theorem projInclusion_full_faithful : (projInclusion n).Full ∧ (projInclusion n).Faithful :=
  ⟨inferInstance, inferInstance⟩

section Derived

variable (n) [HasKernels (ArcModule n)] [HasCokernels (ArcModule n)]
  [HasFiniteProducts (ArcModule n)]
  [∀ {X Y : ArcModule n} (f : X ⟶ Y), IsIso (Abelian.coimageImageComparison f)]

/-- Degenerate: `ψ₂` sends a complex that is zero in `Kⁿ` to a zero object of `Dⁿ`. -/
theorem isZero_toDerived_of_isZero (K : ArcHomotopyCategory n) (hK : IsZero K.obj) :
    IsZero ((ArcHomotopyCategory.toDerived n).obj K) := by
  letI := Abelian.ofCoimageImageComparisonIsIso (C := ArcModule n)
  letI := HasDerivedCategory.standard (ArcModule n)
  have h : IsZero (DerivedCategory.Qh.obj K.obj) := DerivedCategory.Qh.map_isZero hK
  exact (IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _ (h.eq_of_src _ _))

end Derived

/-- `F(∅)`, the scalar `(0, 0)`-bimodule `ℤ = H⁰` (through `emptyEquiv`), an object of `S⁰₀`. -/
abbrev emptyGeometric : GeometricBimodule 0 0 :=
  ⟨DiagramBimodule.toArcBimodule emptyTangle isArcBimodule_emptyTangle, isGeometric_diagram _ _⟩

/-- `H¹`, the regular `(1, 1)`-bimodule, as an object of `S¹₁`. -/
abbrev regularGeometric1 : GeometricBimodule 1 1 :=
  ⟨regularBimodule1, isGeometric_regularBimodule1⟩

/-- `F(Vert₂) ≅ H¹` in `S¹₁`, through `vert2Equiv` (degrees and both actions preserved). -/
def vert2IsoRegular : vert2Geometric ≅ regularGeometric1 :=
  ObjectProperty.isoMk _
    { hom := ⟨vert2Equiv.toLinearMap, fun x v => vert2Equiv_actLeft x v,
        fun v y => vert2Equiv_actRight v y, fun j v hv => (mem_grading_vert2_iff j v).1 hv⟩
      inv := ⟨vert2Equiv.symm.toLinearMap,
        fun x v => by
          refine vert2Equiv.injective ?_
          change vert2Equiv (vert2Equiv.symm (coeff1 x * v)) =
            vert2Equiv (DiagramBimodule.actLeft vert2 x (vert2Equiv.symm v))
          rw [vert2Equiv_actLeft, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply],
        fun v y => by
          refine vert2Equiv.injective ?_
          change vert2Equiv (vert2Equiv.symm (v * coeff1 y)) =
            vert2Equiv (DiagramBimodule.actRight vert2 (vert2Equiv.symm v) y)
          rw [vert2Equiv_actRight, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply],
        fun j v hv => (mem_grading_vert2_iff j (vert2Equiv.symm v)).2 (by
          rw [LinearEquiv.apply_symm_apply]; exact hv)⟩
      hom_inv_id := Subtype.ext (LinearMap.ext vert2Equiv.symm_apply_apply)
      inv_hom_id := Subtype.ext (LinearMap.ext vert2Equiv.apply_symm_apply) }

end Khovanov.GeometricSanity

namespace ComplementaryLemmas.GeometricBicategory

open Khovanov

/-- The tensor products of geometric bimodules with each other and with modules are bifunctors. -/
theorem nonempty_tensorBifunctors : Nonempty Khovanov.GeometricBimodule.TensorBifunctors :=
  ⟨ComplementaryLemmas.GeometricBimodule.tensorBifunctors⟩

/-- The geometric bimodules, composed by the tensor product over the arc rings, form `GB`. -/
theorem nonempty_gb : Nonempty GeometricBimoduleBicategory :=
  ⟨ComplementaryLemmas.GeometricBimodule.geometricBimoduleBicategory⟩

/-- The 1-cells `n ⟶ m` of `GB` are as many as the geometric bimodules, which lie in `Type 1`. -/
def gbCellEquiv (G : GeometricBimoduleBicategory) (n m : FlatTangle.TwoCategory.Obj) :
    (letI := G.bicategory; (n ⟶ m : Type 1)) ≃ GeometricBimodule m.as n.as :=
  letI := G.bicategory
  .ofBijective _ (G.obj_bijective n m)

/-- Every geometric bimodule is exactly one 1-cell of `GB`. -/
theorem gb_existsUnique_cell (G : GeometricBimoduleBicategory) {n m : FlatTangle.TwoCategory.Obj}
    (M : GeometricBimodule m.as n.as) :
    letI := G.bicategory
    ∃! f : n ⟶ m, (G.homEquiv n m).functor.obj f = M :=
  letI := G.bicategory
  (G.obj_bijective n m).existsUnique M

/-- The bounded complexes of geometric bimodules, composed by the total complex of the tensor product
over the arc rings, with the chain maps up to homotopy, form `K`. -/
theorem nonempty_homotopyBicategory : Nonempty HomotopyBicategory :=
  ⟨ComplementaryLemmas.GeometricBimodule.geometricHomotopyBicategory⟩

/-- The 1-cells `n ⟶ m` of `K` are as many as the bounded complexes of geometric bimodules, which
lie in `Type 1`. -/
def hbCellEquiv (H : HomotopyBicategory) (n m : FlatTangle.TwoCategory.Obj) :
    (letI := H.bicategory; (n ⟶ m : Type 1)) ≃ GeometricHomotopyCategory m.as n.as :=
  letI := H.bicategory
  .ofBijective _ (H.obj_bijective n m)

/-- Every bounded complex of geometric bimodules is exactly one 1-cell of `K`. -/
theorem hb_existsUnique_cell (H : HomotopyBicategory) {n m : FlatTangle.TwoCategory.Obj}
    (C : GeometricHomotopyCategory m.as n.as) :
    letI := H.bicategory
    ∃! f : n ⟶ m, (H.homEquiv n m).functor.obj f = C :=
  letI := H.bicategory
  (H.obj_bijective n m).existsUnique C

end ComplementaryLemmas.GeometricBicategory

end
