import Canon.AlgebraicGeometry.Prestack.DGScheme
import Canon.AlgebraicGeometry.Prestack.DGScheme.Sanity
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Smooth.Basic

universe u

open CategoryTheory Limits Opposite Polynomial
open scoped TensorProduct

namespace RT.Witnesses.AlgebraicGeometry.Prestack.DGScheme

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.ConnectiveCommAlgebraModel

variable {k : Type u} [Field k]

/-- `R[x]` for a commutative `k`-algebra `R`. -/
noncomputable abbrev polyAlg (R : Under (CommRingCat.of k)) : Under (CommRingCat.of k) :=
  Under.mk (R.hom ≫ CommRingCat.ofHom (C : R.right →+* R.right[X]))

/-- The inclusion `R → R[x]`, dual to the projection `Spec R[x] → Spec R`. -/
noncomputable def polyIncl (R : Under (CommRingCat.of k)) : R ⟶ polyAlg R :=
  Under.homMk (CommRingCat.ofHom C) rfl

/-- `f[x] : R[x] → A[x]` for `f : R → A`. -/
noncomputable def polyMap {R A : Under (CommRingCat.of k)} (f : R ⟶ A) :
    polyAlg R ⟶ polyAlg A :=
  Under.homMk (CommRingCat.ofHom (mapRingHom f.right.hom)) (by
    ext c
    have h := congrArg (fun g => g.hom c) (Under.w f)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
    simp [h])

/-- `coyoneda.map g.op` is precomposition with `g`. -/
theorem coyoneda_map_op_app_apply {C : Type (u + 1)} [Category.{u} C] {X Y : C} (g : X ⟶ Y)
    (B : C) (φ : Y ⟶ B) : (coyoneda.map g.op).app B φ = g ≫ φ :=
  rfl

/-- `R → R[x] → A[x]` equals `R → A → A[x]`. -/
theorem polyIncl_polyMap {R A : Under (CommRingCat.of k)} (f : R ⟶ A) :
    polyIncl R ≫ polyMap f = f ≫ polyIncl A := by
  ext1
  apply CommRingCat.hom_ext
  ext c
  simp [polyIncl, polyMap]

/-- `Spec R[x] → Spec R` is the base change of `Spec R'[x] → Spec R'` along any
`Spec R → Spec R'` (pointwise: `Hom(R[x], B) = Hom(R, B) × B`). -/
theorem isPullback_poly {R A : Under (CommRingCat.of k)} (f : R ⟶ A) :
    IsPullback (coyoneda.map (polyMap f).op) (coyoneda.map (polyIncl A).op)
      (coyoneda.map (polyIncl R).op) (coyoneda.map f.op) := by
  refine IsPullback.of_forall_isPullback_app fun B => ?_
  rw [Types.isPullback_iff]
  refine ⟨?_, fun φ ψ ⟨h₁, h₂⟩ => ?_, fun ψ χ h => ?_⟩
  · rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← Functor.map_comp, ← Functor.map_comp,
      ← op_comp, ← op_comp, polyIncl_polyMap]
  · simp only [coyoneda_map_op_app_apply] at h₁ h₂
    refine Under.UnderMorphism.ext (CommRingCat.hom_ext ?_)
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · exact congrArg (fun g => g.right.hom c) h₂
    · have := congrArg (fun g => g.right.hom X) h₁
      simpa [polyMap] using this
  · simp only [coyoneda_map_op_app_apply] at h ⊢
    refine ⟨Under.homMk (CommRingCat.ofHom (eval₂RingHom χ.right.hom (ψ.right.hom X))) ?_, ?_, ?_⟩
    · ext c
      have := congrArg (fun g => g.hom c) (Under.w χ)
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
      simp [this]
    · refine Under.UnderMorphism.ext (CommRingCat.hom_ext ?_)
      refine Polynomial.ringHom_ext (fun c => ?_) ?_
      · have h₁ := congrArg (fun g => g.right.hom c) h
        simp [polyIncl, polyMap] at h₁ ⊢
        exact h₁.symm
      · simp [polyMap]
    · refine Under.UnderMorphism.ext (CommRingCat.hom_ext ?_)
      ext c
      simp [polyIncl]

/-- `isPullback_poly` along an arbitrary map `Spec A → Spec R` of representables. -/
theorem isPullback_poly' {R : Under (CommRingCat.of k)} {T : (Under (CommRingCat.of k))ᵒᵖ}
    (a : coyoneda.obj T ⟶ coyoneda.obj (op R)) :
    IsPullback (coyoneda.map (polyMap (coyoneda.preimage a).unop).op)
      (coyoneda.map (polyIncl T.unop).op) (coyoneda.map (polyIncl R).op) a := by
  simpa using isPullback_poly (coyoneda.preimage a).unop

/-- Maps out of `R[x]` are determined by their restriction to `R` and the image of `x`. -/
theorem polyAlg_hom_ext {R B : Under (CommRingCat.of k)} {φ ψ : polyAlg R ⟶ B}
    (h₁ : polyIncl R ≫ φ = polyIncl R ≫ ψ) (h₂ : φ.right.hom X = ψ.right.hom X) : φ = ψ := by
  refine Under.UnderMorphism.ext (CommRingCat.hom_ext (Polynomial.ringHom_ext (fun c => ?_) h₂))
  exact congrArg (fun g => g.right.hom c) h₁

/-- `S ⊗_R N = 0` when `N = 0`. -/
theorem tensor_eq_zero {R S N : Type u} [CommRing R] [CommRing S] {_ : Algebra R S}
    [AddCommGroup N] [Module R N] [Subsingleton N] (z : S ⊗[R] N) : z = 0 := by
  induction z using TensorProduct.induction_on with
  | zero => rfl
  | tmul r x => rw [Subsingleton.elim x 0, TensorProduct.tmul_zero]
  | add a b ha hb => rw [ha, hb, add_zero]

/-- A pullback square stays one after precomposing its right leg with an identity. -/
theorem isPullback_id_comp {C : Type*} [Category C] {P X Y Z : C} {h : P ⟶ X}
    {g : P ⟶ Y} {f : X ⟶ Z} {a : Y ⟶ Z} (H : IsPullback h g f a) :
    IsPullback h g (𝟙 X ≫ f) a := by
  rwa [Category.id_comp]

/-- For a commutative `k`-algebra `R` the map `Spec R[x] → Spec R` is flat (`R[x]` is free
over `R`) and smooth. -/
theorem classical_smooth_polyIncl (R : Under (CommRingCat.of k)) :
    (polyIncl R).right.hom.Flat ∧ Smooth (Spec.map (polyIncl R).right) := by
  refine ⟨?_, ?_⟩
  · show (algebraMap R.right R.right[X]).Flat
    rw [RingHom.flat_algebraMap_iff]
    infer_instance
  · show Smooth (Spec.map (CommRingCat.ofHom (algebraMap R.right R.right[X])))
    rw [HasRingHomProperty.Spec_iff (P := @Smooth), CommRingCat.hom_ofHom,
      RingHom.smooth_algebraMap]
    constructor <;> infer_instance

/- Commutative `k`-algebras alone do not form a `ConnectiveCommAlgebraModel`: the free algebra on
a generator of negative degree is missing. The helpers on rings are stated for commutative
`k`-algebras. -/

/-- `k[x]`, the coordinate ring of `𝔸¹`. -/
noncomputable abbrev line (k : Type u) [Field k] : Under (CommRingCat.of k) :=
  polyAlg (Under.mk (𝟙 (CommRingCat.of k)))

/-- The structure map `𝔸¹ → pt` is the projection `Spec k[x] → Spec k`. -/
theorem toPt_line :
    coyoneda.map (Under.mkIdInitial.to (line k)).op =
      coyoneda.map (polyIncl (Under.mk (𝟙 (CommRingCat.of k)))).op := by
  have h : Under.mkIdInitial.to (line k) = polyIncl (Under.mk (𝟙 (CommRingCat.of k))) :=
    Under.mkIdInitial.hom_ext _ _
  rw [h]

/-- Maps out of `k[x]` are determined by the image of `x`. -/
theorem line_hom_ext {B : Under (CommRingCat.of k)} {φ ψ : line k ⟶ B}
    (h : φ.right.hom X = ψ.right.hom X) : φ = ψ :=
  polyAlg_hom_ext (Under.mkIdInitial.hom_ext _ _) h

/-- The ideal `(x²) ⊂ k[x]`. -/
noncomputable abbrev sqIdeal (k : Type u) [Field k] : Ideal (line k).right :=
  Ideal.span {(X : (line k).right) ^ 2}

/-- `k[x]/(x²)`, the coordinate ring of the fat point `Spec k[ε]`, `ε² = 0`. -/
noncomputable abbrev fatPointAlg (k : Type u) [Field k] : Under (CommRingCat.of k) :=
  Under.mk ((line k).hom ≫ CommRingCat.ofHom (Ideal.Quotient.mk (sqIdeal k)))

/-- The quotient `k[x] → k[x]/(x²)`, dual to the closed embedding `Z → 𝔸¹`. -/
noncomputable def fatPointQuot : line k ⟶ fatPointAlg k :=
  Under.homMk (CommRingCat.ofHom (Ideal.Quotient.mk (sqIdeal k))) rfl

/-- `x ↦ x²`, dual to the squaring map `𝔸¹ → 𝔸¹`, `t ↦ t²`. -/
noncomputable def squareMap : line k ⟶ line k :=
  Under.homMk (CommRingCat.ofHom (eval₂RingHom C ((X : (line k).right) ^ 2))) (by
    ext c
    simp)

/-- Evaluation at `0`, dual to the origin `pt → 𝔸¹`. -/
noncomputable def evalZero : line k ⟶ Under.mk (𝟙 (CommRingCat.of k)) :=
  Under.homMk (CommRingCat.ofHom (evalRingHom 0)) (by
    ext c
    exact eval_C)

/-- Composition of maps of commutative `k`-algebras, on elements. -/
theorem comp_right_apply {A B D : Under (CommRingCat.of k)} (f : A ⟶ B) (g : B ⟶ D)
    (x : Under.right (T := CommRingCat) (X := CommRingCat.of k) A) :
    (f ≫ g).right.hom x = g.right.hom (f.right.hom x) :=
  rfl

/-- `fatPointQuot` on elements. -/
theorem fatPointQuot_apply (p : (line k).right) :
    (fatPointQuot (k := k)).right.hom p = Ideal.Quotient.mk (sqIdeal k) p :=
  rfl

/-- `squareMap` on elements. -/
theorem squareMap_apply (p : (line k).right) :
    (squareMap (k := k)).right.hom p = eval₂ C ((X : (line k).right) ^ 2) p :=
  rfl

/-- `evalZero` on elements. -/
theorem evalZero_apply (p : (line k).right) : (evalZero (k := k)).right.hom p = eval 0 p :=
  rfl

/-- The fat point is the fibre of `t ↦ t²` over the origin: `Spec k[x]/(x²) =
𝔸¹ ×_{𝔸¹} pt` (pointwise: `Hom(k[x]/(x²), B) = {b ∈ B | b² = 0}`). -/
theorem isPullback_fatPoint :
    IsPullback (coyoneda.map (fatPointQuot (k := k)).op)
      (coyoneda.map (Under.mkIdInitial.to (fatPointAlg k)).op)
      (coyoneda.map (squareMap (k := k)).op) (coyoneda.map (evalZero (k := k)).op) := by
  have hx : Ideal.Quotient.mk (sqIdeal k) ((X : (line k).right) ^ 2) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have h0 : IsInitial (Under.mk (𝟙 (CommRingCat.of k))) := Under.mkIdInitial
  have hw : squareMap (k := k) ≫ fatPointQuot (k := k) =
      evalZero (k := k) ≫ Under.mkIdInitial.to (fatPointAlg k) := by
    refine line_hom_ext ?_
    simp only [comp_right_apply, squareMap_apply, evalZero_apply, eval₂_X, eval_X, map_zero]
    exact hx
  refine IsPullback.of_forall_isPullback_app fun B => ?_
  rw [Types.isPullback_iff]
  refine ⟨?_, fun φ ψ ⟨h₁, _⟩ => ?_, fun ψ χ h => ?_⟩
  · rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← Functor.map_comp, ← Functor.map_comp,
      ← op_comp, ← op_comp, hw]
  · simp only [coyoneda_map_op_app_apply] at h₁
    refine Under.UnderMorphism.ext (CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext ?_))
    exact RingHom.ext fun x => congrArg (fun g => g.right.hom x) h₁
  · simp only [coyoneda_map_op_app_apply] at h
    have hψ : ψ.right.hom ((X : (line k).right) ^ 2) = 0 := by
      have := congrArg (fun g => g.right.hom X) h
      simpa only [comp_right_apply, squareMap_apply, evalZero_apply, eval₂_X, eval_X,
        map_zero] using this
    have hI : ∀ a ∈ sqIdeal k, ψ.right.hom a = 0 := fun a ha => by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
      rw [map_mul, hψ, zero_mul]
    refine ⟨Under.homMk (CommRingCat.ofHom (Ideal.Quotient.lift (sqIdeal k) ψ.right.hom hI)) ?_,
      ?_, h0.hom_ext _ _⟩
    · ext c
      have := congrArg (fun g => g.hom c) (Under.w ψ)
      first
        | exact this
        | simpa using this
    · refine Under.UnderMorphism.ext (CommRingCat.hom_ext (RingHom.ext fun c => ?_))
      exact Ideal.Quotient.lift_mk (sqIdeal k) _ hI

/-- The multiplicative group `𝔾_m`, `A ↦ Aˣ`, on commutative `k`-algebras. -/
noncomputable def gm (k : Type u) [Field k] : Under (CommRingCat.of k) ⥤ GrpCat.{u} where
  obj A := GrpCat.of (Under.right (T := CommRingCat) (X := CommRingCat.of k) A)ˣ
  map f := GrpCat.ofHom (Units.map (Under.Hom.right f).hom.toMonoidHom)
  map_id _ := by
    ext
    rfl
  map_comp _ _ := by
    ext
    rfl

/-- `𝔾_m`, `A ↦ H⁰(A)ˣ`, acting on itself by left multiplication, in any model over `ℚ`: the trivial
`𝔾_m`-torsor (Frenkel–Gaitsgory §0.10: `K` acting on the trivial torsor `F_K = K`). -/
noncomputable def gmLeftMul (M : ConnectiveCommAlgebraModel ℚ) :
    M.PrestackAction (M.H0 ⋙ gm ℚ) ((M.H0 ⋙ gm ℚ) ⋙ forget GrpCat) :=
  leftMul (M.H0 ⋙ gm ℚ)

end RT.Witnesses.AlgebraicGeometry.Prestack.DGScheme
