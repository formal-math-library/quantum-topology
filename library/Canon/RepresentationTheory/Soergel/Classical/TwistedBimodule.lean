import Canon.Lemmas.ComplementaryLemmas.Soergel.Demazure
import Canon.Lemmas.RepresentationTheory.Soergel.BottSamelsonGrading
import Canon.RepresentationTheory.Hecke.Cells.Twisted
import Canon.RepresentationTheory.Soergel.Bimodule.Standard

/-!
# Graded bimodules twisted by a diagram automorphism

A diagram automorphism `ι` of a Coxeter group acts on the polynomial ring `R` and twists the graded
`R`-bimodules, `M ↦ M^♯`. For an element `x` fixed by `ι` the standard bimodule `R_x` is isomorphic
to its twist, and `standardTrace` measures an isomorphism `M^♯ → M` on the maps from `M` to `R_x`.
-/

universe u v

open CategoryTheory Module TensorProduct
open SymmetricAlgebra (evenGrading)

namespace ComplementaryLemmas.TwistedBimodule

open scoped GradedBimodule

section Twist

variable {k : Type*} {R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {𝒜 : ℤ → Submodule k R} [GradedAlgebra 𝒜]

theorem isGrading_twist (σ : R →ₐ[k] R) (hσ : ∀ {i r}, r ∈ 𝒜 i → σ r ∈ 𝒜 i)
    (M : GradedBimodule.{u, v} 𝒜) : Bimodule.IsGrading 𝒜 ((ModuleCat.restrictScalars
      (Algebra.TensorProduct.map σ (AlgHom.op σ)).toRingHom).obj M.bimod) M.grading where
  isInternal := M.isGrading.isInternal
  left_mem {i j r m} hr hm := by
    have h := M.isGrading.left_mem (hσ hr) hm
    change Algebra.TensorProduct.map σ (AlgHom.op σ) (r ⊗ₜ 1) • (show M.bimod from m) ∈ _
    rwa [Algebra.TensorProduct.map_tmul, map_one]
  right_mem {i j r m} hr hm := by
    have h := M.isGrading.right_mem (hσ hr) hm
    change Algebra.TensorProduct.map σ (AlgHom.op σ) (1 ⊗ₜ .op r) • (show M.bimod from m) ∈ _
    rwa [Algebra.TensorProduct.map_tmul, map_one]

/-- The graded bimodule `M^♯`: the same graded group, on which `r` acts, from the left and from the
right, as `σ r` does on `M`; a map of bimodules is also one of the twisted bimodules. -/
noncomputable def twist (σ : R →ₐ[k] R) (hσ : ∀ {i r}, r ∈ 𝒜 i → σ r ∈ 𝒜 i) :
    GradedBimodule.{u, v} 𝒜 ⥤ GradedBimodule.{u, v} 𝒜 where
  obj M :=
    { bimod := (ModuleCat.restrictScalars
        (Algebra.TensorProduct.map σ (AlgHom.op σ)).toRingHom).obj M.bimod
      grading := M.grading
      isGrading := isGrading_twist σ hσ M }
  map f := ⟨(ModuleCat.restrictScalars _).map f.hom, f.map_mem⟩
  map_id M := GradedBimodule.Hom.ext ((ModuleCat.restrictScalars _).map_id M.bimod)
  map_comp f g := GradedBimodule.Hom.ext ((ModuleCat.restrictScalars _).map_comp f.hom g.hom)

variable (σ : R →ₐ[k] R) (hσ : ∀ {i r}, r ∈ 𝒜 i → σ r ∈ 𝒜 i)

/-- The elements of the `m`-fold twist of `M` are those of `M`. -/
noncomputable def element (M : GradedBimodule.{u, v} 𝒜) (m : ℕ) :
    (((twist σ hσ).nthIterate m).obj M).bimod ≃+ M.bimod :=
  m.rec (AddEquiv.refl _) fun _ e ↦ e

theorem element_smul (M : GradedBimodule.{u, v} 𝒜) (m : ℕ) (t : R ⊗[k] Rᵐᵒᵖ)
    (y : (((twist σ hσ).nthIterate m).obj M).bimod) :
    element σ hσ M m (t • y) =
      Algebra.TensorProduct.map (σ ^ m) (AlgHom.op (σ ^ m)) t • element σ hσ M m y := by
  induction m generalizing t with
  | zero =>
    have : Algebra.TensorProduct.map (σ ^ 0) (AlgHom.op (σ ^ 0)) = AlgHom.id k (R ⊗[k] Rᵐᵒᵖ) :=
      Algebra.TensorProduct.ext' fun _ _ ↦ rfl
    rw [this]
    rfl
  | succ m ih =>
    refine (ih (Algebra.TensorProduct.map σ (AlgHom.op σ) t) y).trans ?_
    have : (Algebra.TensorProduct.map (σ ^ m) (AlgHom.op (σ ^ m))).comp
        (Algebra.TensorProduct.map σ (AlgHom.op σ)) =
        Algebra.TensorProduct.map (σ ^ (m + 1)) (AlgHom.op (σ ^ (m + 1))) := by
      rw [pow_succ]
      exact Algebra.TensorProduct.ext' fun _ _ ↦ rfl
    exact congrArg (· • element σ hσ M m y) (DFunLike.congr_fun this t)

theorem element_mem (M : GradedBimodule.{u, v} 𝒜) (m : ℕ) {i : ℤ}
    {y : (((twist σ hσ).nthIterate m).obj M).bimod} :
    element σ hσ M m y ∈ M.grading i ↔ y ∈ (((twist σ hσ).nthIterate m).obj M).grading i := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih

theorem element_map {M N : GradedBimodule.{u, v} 𝒜} (f : M ⟶ N) (m : ℕ)
    (y : (((twist σ hσ).nthIterate m).obj M).bimod) :
    element σ hσ N m ((((twist σ hσ).nthIterate m).map f).hom.hom y) =
      f.hom.hom (element σ hσ M m y) := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih y

theorem element_smul_of_pow {n : ℕ} (h : σ ^ n = 1) (M : GradedBimodule.{u, v} 𝒜)
    (t : R ⊗[k] Rᵐᵒᵖ) (y : (((twist σ hσ).nthIterate n).obj M).bimod) :
    element σ hσ M n (t • y) = t • element σ hσ M n y := by
  rw [element_smul, h]
  have : Algebra.TensorProduct.map (1 : R →ₐ[k] R) (AlgHom.op 1) = AlgHom.id k (R ⊗[k] Rᵐᵒᵖ) :=
    Algebra.TensorProduct.ext' fun _ _ ↦ rfl
  rw [this]
  rfl

/-- The `n`-periodic functor `M ↦ M^♯` of graded bimodules, for `σ ^ n = 1`. -/
noncomputable def periodicTwist {n : ℕ} (hn : 0 < n) (h : σ ^ n = 1) :
    PeriodicFunctor (GradedBimodule.{u, v} 𝒜) n where
  functor := twist σ hσ
  pos := hn
  period := NatIso.ofComponents
    (fun M ↦
      let e : (((twist σ hσ).nthIterate n).obj M).bimod ≃ₗ[R ⊗[k] Rᵐᵒᵖ] M.bimod :=
        { element σ hσ M n with map_smul' := element_smul_of_pow σ hσ h M }
      { hom := ⟨ModuleCat.ofHom e.toLinearMap, fun hm ↦ (element_mem σ hσ M n).2 hm⟩
        inv := ⟨ModuleCat.ofHom e.symm.toLinearMap, fun {i m} hm ↦ (element_mem σ hσ M n).1 (by
          change e (e.symm m) ∈ _
          rwa [e.apply_symm_apply])⟩
        hom_inv_id := GradedBimodule.Hom.ext (ModuleCat.hom_ext
          (LinearMap.ext e.symm_apply_apply))
        inv_hom_id := GradedBimodule.Hom.ext (ModuleCat.hom_ext
          (LinearMap.ext e.apply_symm_apply)) })
    fun f ↦ GradedBimodule.Hom.ext (ModuleCat.hom_ext
      (LinearMap.ext fun y ↦ element_map σ hσ f n y))

variable {n : ℕ} (hn : 0 < n) (h : σ ^ n = 1)

instance : (periodicTwist.{u, v} (𝒜 := 𝒜) σ hσ hn h).functor.Additive := ⟨rfl⟩

instance : (periodicTwist.{u, v} (𝒜 := 𝒜) σ hσ hn h).functor.Linear k where
  map_smul f c := GradedBimodule.Hom.ext (ModuleCat.hom_ext (LinearMap.ext fun m ↦
    congrArg (· • f.hom.hom m)
      (AlgHom.commutes (Algebra.TensorProduct.map σ (AlgHom.op σ)) c).symm))

end Twist

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type u} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] {P : M.Realization k h} {W : Type*}
  [Group W] {cs : CoxeterSystem M W}

omit [Module.Free k h] [Module.Finite k h] in
theorem lift_mem_evenGrading (L : Dual k h →ₗ[k] Dual k h) {i : ℤ} {r : SymPol k h}
    (hr : r ∈ evenGrading k (Dual k h) i) :
    SymmetricAlgebra.lift (SymmetricAlgebra.ι k _ ∘ₗ L) r ∈ evenGrading k (Dual k h) i := by
  rw [evenGrading] at hr ⊢
  split_ifs at hr ⊢
  · have hle : (LinearMap.range (SymmetricAlgebra.ι k (Dual k h))).map
        (SymmetricAlgebra.lift (SymmetricAlgebra.ι k _ ∘ₗ L)).toLinearMap ≤
          LinearMap.range (SymmetricAlgebra.ι k (Dual k h)) := by
      rintro _ ⟨_, ⟨φ, rfl⟩, rfl⟩
      simp only [AlgHom.toLinearMap_apply, SymmetricAlgebra.lift_ι_apply,
        LinearMap.comp_apply, LinearMap.mem_range_self]
    have hm := Submodule.mem_map_of_mem
      (f := (SymmetricAlgebra.lift (SymmetricAlgebra.ι k _ ∘ₗ L)).toLinearMap) hr
    rw [Submodule.map_pow] at hm
    exact pow_le_pow_left' hle _ hm
  · rw [Submodule.mem_bot] at hr ⊢
    rw [hr, map_zero]

variable (ι : P.TwistDatum)

theorem aut_mem {i : ℤ} {r : SymPol k h} (hr : r ∈ evenGrading k (Dual k h) i) :
    ι.aut.toAlgHom r ∈ evenGrading k (Dual k h) i :=
  lift_mem_evenGrading ι.dualAut.toLinearMap hr

theorem aut_pow : ι.aut.toAlgHom ^ ι.order = 1 := by
  have hm (m : ℕ) (ξ : Dual k h) : (ι.aut.toAlgHom ^ m) (SymmetricAlgebra.ι k _ ξ) =
      SymmetricAlgebra.ι k _ ((ι.dualAut ^ m) ξ) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', pow_succ', AlgHom.mul_apply, ih]
      exact SymmetricAlgebra.lift_ι_apply _ _
  refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun ξ ↦ ?_)
  exact (hm _ ξ).trans (by rw [ι.dualAut_pow]; rfl)

/-- The `n`-periodic functor `M ↦ M^♯` of graded `R`-bimodules given by `ι`, where `ιⁿ = 1`. -/
noncomputable abbrev sharp :
    PeriodicFunctor (GradedBimodule.{u, u} (evenGrading k (Dual k h))) ι.order :=
  periodicTwist ι.aut.toAlgHom (aut_mem ι) ι.order_pos (aut_pow ι)

variable {x : W} (hx : ∀ r, ι.aut.symm (P.polyAction cs x (ι.aut r)) = P.polyAction cs x r)

include hx in
theorem symm_productMap (t : SymPol k h ⊗[k] (SymPol k h)ᵐᵒᵖ) (m : SymPol k h) :
    ι.aut.symm (Algebra.TensorProduct.productMap (AlgHom.id k (SymPol k h))
      ((P.polyAction cs x).comp (AlgEquiv.toOpposite k (SymPol k h)).symm.toAlgHom)
        (Algebra.TensorProduct.map ι.aut.toAlgHom (AlgHom.op ι.aut.toAlgHom) t) * m) =
      Algebra.TensorProduct.productMap (AlgHom.id k (SymPol k h))
        ((P.polyAction cs x).comp (AlgEquiv.toOpposite k (SymPol k h)).symm.toAlgHom) t *
          ι.aut.symm m := by
  rw [map_mul]
  refine congrArg (· * _) (DFunLike.congr_fun (F := _ →ₐ[k] _) (f := (ι.aut.symm.toAlgHom.comp
    (Algebra.TensorProduct.productMap _ _)).comp (Algebra.TensorProduct.map _ _))
      (Algebra.TensorProduct.ext' fun a b ↦ ?_) t)
  change ι.aut.symm (ι.aut a * P.polyAction cs x (ι.aut b.unop)) = a * P.polyAction cs x b.unop
  rw [map_mul, hx, AlgEquiv.symm_apply_apply]

/-- The isomorphism `f_x[i] : R_x[i]^♯ → R_x[i]`, `r ↦ ι⁻¹(r)`, for `x` fixed by `ι`. -/
noncomputable def standardMap (i : ℤ) :
    (sharp ι).functor.obj (P.gradedStandardBimodule cs x i) ⟶ P.gradedStandardBimodule cs x i where
  hom := ConcreteCategory.ofHom (C := ModuleCat (SymPol k h ⊗[k] (SymPol k h)ᵐᵒᵖ))
    (show ((sharp ι).functor.obj (P.gradedStandardBimodule cs x i)).bimod
        →ₗ[SymPol k h ⊗[k] (SymPol k h)ᵐᵒᵖ] (P.gradedStandardBimodule cs x i).bimod from
      { ι.aut.symm.toAddEquiv with map_smul' := symm_productMap ι hx })
  map_mem := lift_mem_evenGrading ι.dualAut.symm.toLinearMap

theorem isIso_standardMap (i : ℤ) : IsIso (standardMap ι hx i) := by
  let e := LinearEquiv.ofBijective (standardMap ι hx i).hom.hom ι.aut.symm.bijective
  have he (m : SymPol k h) : e.symm m = ι.aut m :=
    (LinearEquiv.symm_apply_eq e).2 (ι.aut.symm_apply_apply m).symm
  refine ⟨⟨ConcreteCategory.ofHom (C := ModuleCat _) e.symm.toLinearMap, fun {j m} hm ↦ ?_⟩,
    GradedBimodule.Hom.ext (ModuleCat.hom_ext (LinearMap.ext e.symm_apply_apply)),
    GradedBimodule.Hom.ext (ModuleCat.hom_ext (LinearMap.ext e.apply_symm_apply))⟩
  exact (congrArg (· ∈ evenGrading k (Dual k h) (j + i)) (he m)).mpr
    (lift_mem_evenGrading ι.dualAut.toLinearMap hm)

theorem iterateStr_standardMap (i : ℤ) (m : ℕ) (y : (((sharp ι).functor.nthIterate m).obj
    (P.gradedStandardBimodule cs x i)).bimod) :
    ((⟨_, standardMap ι hx i⟩ :
      Endofunctor.Algebra (sharp ι).functor).iterateStr m).hom.hom y =
      ι.aut.symm^[m] (element ι.aut.toAlgHom (aut_mem ι)
        (P.gradedStandardBimodule cs x i) m y) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    exact (congrArg ι.aut.symm (ih y)).trans (Function.iterate_succ_apply' _ _ _).symm

theorem isTwisted_standardMap (i : ℤ) :
    (sharp ι).IsTwisted ⟨P.gradedStandardBimodule cs x i, standardMap ι hx i⟩ := by
  refine ⟨isIso_standardMap ι hx i,
    GradedBimodule.Hom.ext (ModuleCat.hom_ext (LinearMap.ext fun y ↦ ?_))⟩
  refine (iterateStr_standardMap ι hx i ι.order y).trans ?_
  have h1 (m : ℕ) (r : SymPol k h) : ι.aut.symm^[m] ((ι.aut.toAlgHom ^ m) r) = r := by
    induction m generalizing r with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply, pow_succ', AlgHom.mul_apply]
      exact (congrArg _ (ι.aut.symm_apply_apply _)).trans (ih r)
  have h2 (r : SymPol k h) : ι.aut.symm^[ι.order] r = r := by
    have := h1 ι.order r
    rwa [aut_pow ι] at this
  exact h2 _

/-- The object `(R_x[i], f_x[i])` of the twisted category `R^♯`. -/
noncomputable def standard (i : ℤ) : (sharp ι).Twisted := ⟨_, isTwisted_standardMap ι hx i⟩

variable (cs P x) in
/-- The part of degree `i` of `H R_{>0}`, where `H` is the sum of the `Hom(N, R_x[i])` as an
`R`-bimodule: the span of the maps `m ↦ f(m r)` with `r` homogeneous of a positive degree `j` and
`f : N → R_x[i - j]`. -/
noncomputable def positivePart (i : ℤ) (N : GradedBimodule.{u, u} (evenGrading k (Dual k h))) :
    Submodule k (N ⟶ P.gradedStandardBimodule cs x i) :=
  Submodule.span k {g | ∃ (j : ℤ) (r : SymPol k h) (f : N ⟶ P.gradedStandardBimodule cs x (i - j)),
    0 < j ∧ r ∈ evenGrading k (Dual k h) j ∧
      ∀ m, g.hom.hom m = f.hom.hom (((1 : SymPol k h) ⊗ₜ[k] MulOpposite.op r) • m)}

theorem positivePart_le (i : ℤ) (X : (sharp ι).Twisted) :
    positivePart P cs x i X.obj.a ≤
      (positivePart P cs x i X.obj.a).comap ((sharp ι).bang k X (standard ι hx i)) := by
  have := X.property.1
  refine Submodule.span_le.2 ?_
  rintro g ⟨j, r, f, hj, hr, hg⟩
  refine Submodule.subset_span ⟨j, ι.aut.symm r,
    inv X.obj.str ≫ (sharp ι).functor.map f ≫ standardMap ι hx (i - j), hj,
    lift_mem_evenGrading ι.dualAut.symm.toLinearMap hr, fun m ↦ ?_⟩
  have h : (inv X.obj.str).hom.hom (((1 : SymPol k h) ⊗ₜ[k] MulOpposite.op (ι.aut.symm r)) • m) =
      ((1 : SymPol k h) ⊗ₜ[k] MulOpposite.op r) •
        (show X.obj.a.bimod from (inv X.obj.str).hom.hom m) := by
    refine (map_smul (inv X.obj.str).hom.hom _ m).trans ?_
    change Algebra.TensorProduct.map ι.aut.toAlgHom (AlgHom.op ι.aut.toAlgHom)
      (1 ⊗ₜ .op (ι.aut.symm r)) • (show X.obj.a.bimod from (inv X.obj.str).hom.hom m) = _
    rw [Algebra.TensorProduct.map_tmul, map_one]
    exact congrArg (fun r : SymPol k h ↦ ((1 : SymPol k h) ⊗ₜ[k] MulOpposite.op r) •
      (show X.obj.a.bimod from (inv X.obj.str).hom.hom m)) (ι.aut.apply_symm_apply r)
  change ι.aut.symm (g.hom.hom ((inv X.obj.str).hom.hom m)) =
    ι.aut.symm (f.hom.hom ((inv X.obj.str).hom.hom (_ • m)))
  rw [h]
  exact congrArg ι.aut.symm (hg _)

/-- The number `ε^x_i(M, φ)`: the trace of `f ↦ f_x[i] ∘ f^♯ ∘ φ⁻¹` on the part of degree `i` of
`H / H R_{>0}`, where `H` is the sum of the `Hom(M, R_x[i])`. -/
noncomputable def standardTrace (i : ℤ) (X : (sharp ι).Twisted) : k :=
  (sharp ι).twistedTrace k X (standard ι hx i) (positivePart P cs x i X.obj.a)
    (positivePart_le ι hx i X)

variable (P cs) in
/-- The Bott–Samelson bimodule of an expression as an `R ⊗ Rᵐᵒᵖ`-module. -/
noncomputable def bottSamelsonBimod (w : List B) :
    ModuleCat.{u} (SymPol k h ⊗[k] (SymPol k h)ᵐᵒᵖ) :=
  (ModuleCat.restrictScalars (Algebra.TensorProduct.map (AlgHom.id k (SymPol k h))
    (AlgEquiv.toOpposite k (SymPol k h)).symm.toAlgHom).toRingHom).obj
      (ModuleCat.of _ (P.BottSamelson cs w))

theorem bottSamelsonBimod_smul (w : List B) (f g : SymPol k h) (m : P.BottSamelson cs w) :
    (show P.BottSamelson cs w from
      (f ⊗ₜ[k] MulOpposite.op g : SymPol k h ⊗[k] (SymPol k h)ᵐᵒᵖ) •
        (show bottSamelsonBimod P cs w from m)) =
      P.bottSamelsonHom cs w 0 f * P.bottSamelsonHom cs w (Fin.last _) g * m := by
  refine congrArg (fun a : P.BottSamelson cs w ↦ a * m) ?_
  refine (congrArg (Ideal.Quotient.mk (P.bottSamelsonIdeal cs w)) ?_).trans (map_mul _ _ _)
  exact Algebra.TensorProduct.productMap_apply_tmul _ _ f g

theorem bottSamelsonHom_mul_mem {w : List B} (a : Fin (w.length + 1)) {i j : ℤ} {r : SymPol k h}
    {m : P.BottSamelson cs w} (hr : r ∈ evenGrading k (Dual k h) i)
    (hm : m ∈ P.bottSamelsonGrading cs w j) :
    P.bottSamelsonHom cs w a r * m ∈ P.bottSamelsonGrading cs w (i + j) := by
  rw [evenGrading] at hr
  split_ifs at hr with hi
  · obtain ⟨h0, n, rfl⟩ := hi
    have h := P.mul_mem_bottSamelsonGrading cs (P.bottSamelsonSingle_mem_grading cs w a hr) hm
    rwa [show 2 * (((n + n).toNat / 2 : ℕ) : ℤ) - w.length + j + w.length = n + n + j by
      omega] at h
  · rw [(Submodule.mem_bot k).1 hr, map_zero, zero_mul]
    exact zero_mem _

variable (P cs) in
theorem isGrading_bottSamelson (w : List B) : Bimodule.IsGrading (evenGrading k (Dual k h))
    (bottSamelsonBimod P cs w) (P.bottSamelsonGrading cs w) where
  isInternal := P.isInternal_bottSamelsonGrading cs w
  left_mem {i j r m} hr hm := by
    have h := bottSamelsonBimod_smul w r 1 (show P.BottSamelson cs w from m)
    rw [map_one, mul_one] at h
    exact (congrArg (· ∈ P.bottSamelsonGrading cs w (i + j)) h).mpr
      (bottSamelsonHom_mul_mem 0 hr hm)
  right_mem {i j r m} hr hm := by
    have h := bottSamelsonBimod_smul w 1 r (show P.BottSamelson cs w from m)
    rw [map_one, one_mul] at h
    exact add_comm i j ▸ (congrArg (· ∈ P.bottSamelsonGrading cs w (i + j)) h).mpr
      (bottSamelsonHom_mul_mem (Fin.last _) hr hm)

variable (P cs) in
/-- The Bott–Samelson bimodule `B_w` of an expression `w` as a graded bimodule. -/
noncomputable def gradedBottSamelson (w : List B) :
    GradedBimodule.{u, u} (evenGrading k (Dual k h)) :=
  ⟨_, _, isGrading_bottSamelson P cs w⟩

end ComplementaryLemmas.TwistedBimodule
