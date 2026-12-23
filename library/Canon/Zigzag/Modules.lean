import Canon.GradedModule.HomogeneousModuleCat
import Canon.Lemmas.GradedModule.Abelian
import Canon.Lemmas.GradedModule.FiniteGeneration
import Canon.Zigzag.ModuleCat
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.ObjectProperty.EpiMono
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Graded modules over the zigzag algebra and tensoring with `P_i ⊗ ᵢP`

For a field `k` the finitely generated graded left modules over `A_m = ZigzagAlgebra k m` form an
abelian category. On it the functor `M ↦ (P_i ⊗ₖ ᵢP) ⊗_A M = P_i ⊗ₖ e_i M`, with `P_i = A e_i`,
is exact, and multiplication gives a natural transformation to the identity.

## Main definitions

* `ZigzagAlgebra.projectiveTensor`: the functor `M ↦ P_i ⊗ₖ e_i M`.
* `ZigzagAlgebra.evaluation`: the multiplication `P_i ⊗ₖ e_i M → M`.
-/

universe u

open CategoryTheory Limits TensorProduct

noncomputable section

namespace ZigzagAlgebra

variable {k : Type u} [Field k] {m : ℕ}

instance : Module.Finite k (ZigzagAlgebra k m) :=
  Module.Finite.equiv (equivProd.linearEquiv k).symm

instance : IsNoetherianRing (ZigzagAlgebra k m) :=
  IsNoetherianRing.of_finite k _

/-- A submodule of a finitely generated module is finitely generated, the algebra being Noetherian. -/
theorem finiteModules_of_injective {X Y : GradedModuleCatB (grading k m)} (f : X ⟶ Y)
    (hf : Function.Injective f.1) (hY : finiteModules k m Y) : finiteModules k m X :=
  haveI : Module.Finite (ZigzagAlgebra k m) Y := hY
  haveI : IsNoetherian (ZigzagAlgebra k m) Y := isNoetherian_of_isNoetherianRing_of_finite _ _
  Module.Finite.of_injective f.1 hf

/-- A quotient of a finitely generated module is finitely generated. -/
theorem finiteModules_of_surjective {X Y : GradedModuleCatB (grading k m)} (f : X ⟶ Y)
    (hf : Function.Surjective f.1) (hX : finiteModules k m X) : finiteModules k m Y :=
  haveI : Module.Finite (ZigzagAlgebra k m) X := hX
  Module.Finite.of_surjective f.1 hf

/-- A finite sum of finitely generated modules is finitely generated. -/
theorem finiteModules_biproduct {J : Type} [Finite J] (S : J → GradedModuleCatB (grading k m))
    (hS : ∀ j, finiteModules k m (S j)) : finiteModules k m (⨁ S) :=
  GradedModuleCatB.finite_biproduct S hS

instance : (finiteModules k m).IsClosedUnderSubobjects where
  prop_of_mono f _ hY := finiteModules_of_injective f (GradedModuleCatB.injective_of_mono f) hY

instance : (finiteModules k m).IsClosedUnderQuotients where
  prop_of_epi f _ hX := finiteModules_of_surjective f (GradedModuleCatB.surjective_of_epi_hom f) hX

instance : (finiteModules k m).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ :=
    { limitsOfShape_le := by
        rintro X ⟨p⟩
        let S : J → GradedModuleCatB (grading k m) := fun j => p.diag.obj ⟨j⟩
        let f : X ⟶ ⨁ S := biproduct.lift fun j => p.π.app ⟨j⟩
        have : Mono f := ⟨fun g h hgh => p.isLimit.hom_ext fun ⟨j⟩ => by
          simpa [f] using congrArg (· ≫ biproduct.π S j) hgh⟩
        exact ObjectProperty.prop_of_mono _ f
          (finiteModules_biproduct S fun j => p.prop_diag_obj ⟨j⟩) }

instance : (finiteModules k m).ContainsZero where
  exists_zero :=
    haveI : (finiteModules k m).IsClosedUnderLimitsOfShape (Discrete.{0} PEmpty) :=
      ObjectProperty.IsClosedUnderFiniteProducts.isClosedUnderLimitsOfShape _
    ⟨⊤_ _, (HasZeroObject.zeroIsTerminal.uniqueUpToIso terminalIsTerminal).isZero_iff.1
      (isZero_zero _), (finiteModules k m).prop_terminal⟩

/-- The ground field acts on a module through the algebra. -/
@[implicit_reducible]
def scalarModule (M : GradedModuleCatB (grading k m)) : Module k M :=
  Module.compHom M (algebraMap k (ZigzagAlgebra k m))

attribute [local instance] scalarModule

local instance (M : GradedModuleCatB (grading k m)) :
    IsScalarTower k (ZigzagAlgebra k m) M :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

local instance (M : GradedModuleCatB (grading k m)) :
    SMulCommClass (ZigzagAlgebra k m) k M :=
  SMulCommClass.symm k (ZigzagAlgebra k m) M

/-- The left ideal `P_i = A e_i`: the elements fixed by `e_i` from the right. -/
def projectiveIdeal (i : Fin m) : Submodule (ZigzagAlgebra k m) (ZigzagAlgebra k m) where
  carrier := {a | a * e i = a}
  zero_mem' := zero_mul _
  add_mem' {a b} ha hb := by
    change (a + b) * e i = a + b
    rw [add_mul, ha, hb]
  smul_mem' c a ha := by
    change c * a * e i = c * a
    rw [mul_assoc, ha]

/-- Components of elements of `P_i` lie in `P_i`. -/
theorem component_mem_projectiveIdeal {i : Fin m} (n : ℤ) {a : ZigzagAlgebra k m}
    (ha : a ∈ projectiveIdeal i) : component n a ∈ projectiveIdeal i := by
  change a * e i = a at ha
  change component n a * e i = component n a
  have he : ∀ j x, (e i : ZigzagAlgebra k m).arrowAt j x = 0 := fun j x => by
    simp [arrowAt, e]
  have h : component n (a * e i) = component n a * e i := by
    ext x <;> simp only [component, LinearMap.coe_mk, AddHom.coe_mk, mul_idem, mul_arrow, mul_loop,
      he, mul_zero, Finset.sum_const_zero, add_zero] <;> simp [e] <;> split_ifs <;> simp [arrowAt]
  rw [← h, ha]

/-- The part of degree `n` of `P_i`. -/
def projectiveDeg (i : Fin m) (n : ℤ) : Submodule k (projectiveIdeal (k := k) i) :=
  (grading k m n).comap ((projectiveIdeal i).subtype.restrictScalars k)

theorem isInternal_projectiveDeg (i : Fin m) :
    DirectSum.IsInternal (projectiveDeg (k := k) i) := by
  let π : ℤ → projectiveIdeal (k := k) i →ₗ[k] projectiveIdeal (k := k) i := fun n =>
    { toFun := fun a => ⟨component n a, component_mem_projectiveIdeal n a.2⟩
      map_add' := fun a b => Subtype.ext (map_add (component n) _ _)
      map_smul' := fun c a => Subtype.ext (LinearMap.map_smul (component n) c _) }
  refine Soergel.Internal.isInternal_of_proj _ ?_ π ?_ ?_
  · rw [eq_top_iff]
    intro a _
    have ha : a = π 0 a + π 1 a + π 2 a :=
      Subtype.ext (show (a : ZigzagAlgebra k m) = component 0 (a : ZigzagAlgebra k m) +
        component 1 (a : ZigzagAlgebra k m) + component 2 (a : ZigzagAlgebra k m) by
          ext <;> simp [component])
    have hmem : ∀ n, π n a ∈ projectiveDeg i n := fun n =>
      ⟨fun h => by simp [π, component, h], fun h => by simp [π, component, h],
        fun h => by simp [π, component, h]⟩
    rw [ha]
    exact add_mem (add_mem (Submodule.mem_iSup_of_mem 0 (hmem 0))
      (Submodule.mem_iSup_of_mem 1 (hmem 1))) (Submodule.mem_iSup_of_mem 2 (hmem 2))
  · intro n a (ha : (a : ZigzagAlgebra k m) ∈ grading k m n)
    refine Subtype.ext (ZigzagAlgebra.ext ?_ ?_ ?_)
    · by_cases h : n = 0 <;> simp [π, component, h, ha.1]
    · by_cases h : n = 1 <;> simp [π, component, h, ha.2.1]
    · by_cases h : n = 2 <;> simp [π, component, h, ha.2.2]
  · intro n n' hne a (ha : (a : ZigzagAlgebra k m) ∈ grading k m n')
    refine Subtype.ext (ZigzagAlgebra.ext ?_ ?_ ?_)
    · by_cases h : n = 0
      · simp [π, component, h, ha.1 (fun h' => hne (h.trans h'.symm))]
      · simp [π, component, h]
    · by_cases h : n = 1
      · simp [π, component, h, ha.2.1 (fun h' => hne (h.trans h'.symm))]
      · simp [π, component, h]
    · by_cases h : n = 2
      · simp [π, component, h, ha.2.2 (fun h' => hne (h.trans h'.symm))]
      · simp [π, component, h]

/-- The subspace `e_i M = ᵢP ⊗_A M` of a module. -/
def idemPart (i : Fin m) (M : GradedModuleCatB (grading k m)) : Submodule k M where
  carrier := {x | (e i : ZigzagAlgebra k m) • x = x}
  zero_mem' := smul_zero _
  add_mem' {x y} hx hy := by
    change (e i : ZigzagAlgebra k m) • (x + y) = x + y
    rw [smul_add, hx, hy]
  smul_mem' c x hx := by
    change (e i : ZigzagAlgebra k m) • c • x = c • x
    rw [smul_comm, hx]

theorem e_mem_grading (i : Fin m) : (e i : ZigzagAlgebra k m) ∈ grading k m 0 :=
  ⟨fun h => absurd rfl h, fun _ => rfl, fun _ => rfl⟩

/-- The homogeneous components of a module as subspaces over `k`. -/
def degSubmodule (M : GradedModuleCatB (grading k m)) (n : ℤ) : Submodule k M where
  carrier := M.deg n
  zero_mem' := zero_mem _
  add_mem' := add_mem
  smul_mem' c x hx := by
    have h := M.smul_mem (SetLike.algebraMap_mem_graded (grading k m) c) hx
    rwa [zero_add] at h

/-- The part of degree `n` of `e_i M`. -/
def idemDeg (i : Fin m) (M : GradedModuleCatB (grading k m)) (n : ℤ) :
    Submodule k (idemPart i M) :=
  (degSubmodule M n).comap (idemPart i M).subtype

theorem isInternal_idemDeg (i : Fin m) (M : GradedModuleCatB (grading k m)) :
    DirectSum.IsInternal (idemDeg i M) := by
  have hM : DirectSum.IsInternal (degSubmodule M) := M.isInternal
  have hcomm : ∀ (n : ℤ) (x : M), (e i : ZigzagAlgebra k m) •
      Soergel.Internal.proj (degSubmodule M) hM n x =
      Soergel.Internal.proj (degSubmodule M) hM n ((e i : ZigzagAlgebra k m) • x) := fun n x =>
    (Soergel.Internal.proj_comm (degSubmodule M) hM
      (DistribSMul.toLinearMap k M (e i : ZigzagAlgebra k m))
      (fun a y hy => by
        have h := M.smul_mem (e_mem_grading (k := k) i) hy
        rwa [zero_add] at h) n x).symm
  let π : ℤ → idemPart i M →ₗ[k] idemPart i M := fun n =>
    { toFun := fun x => ⟨Soergel.Internal.proj (degSubmodule M) hM n x, by
        change (e i : ZigzagAlgebra k m) • _ = _
        rw [hcomm, x.2]⟩
      map_add' := fun x y => Subtype.ext (map_add (Soergel.Internal.proj _ hM n) _ _)
      map_smul' := fun c x =>
        Subtype.ext (LinearMap.map_smul (Soergel.Internal.proj _ hM n) c _) }
  refine Soergel.Internal.isInternal_of_proj _ ?_ π
    (fun n x hx => Subtype.ext (Soergel.Internal.proj_of_mem _ hM hx))
    (fun n n' h x hx => Subtype.ext (Soergel.Internal.proj_of_mem_ne _ hM h hx))
  rw [eq_top_iff]
  intro x _
  obtain ⟨F, hF⟩ := Soergel.Internal.exists_finset_sum_proj (degSubmodule M) hM (x : M)
  have hx : x = ∑ a ∈ F, π a x := Subtype.ext (by
    rw [AddSubmonoidClass.coe_finsetSum]
    exact hF)
  rw [hx]
  exact Submodule.sum_mem _ fun a _ =>
    Submodule.mem_iSup_of_mem a (Soergel.Internal.proj_mem _ hM a _)

/-- The graded module `P_i ⊗ₖ e_i M`, with `A` acting on the left factor. -/
noncomputable def projectiveTensorObj (i : Fin m) (M : GradedModuleCatB (grading k m)) :
    GradedModuleCatB (grading k m) where
  carrier := projectiveIdeal (k := k) i ⊗[k] idemPart i M
  deg n := (HomogeneousModuleCat.tensorPart (projectiveDeg i) (idemDeg i M) n).toAddSubgroup
  isInternal :=
    HomogeneousModuleCat.isInternal_tensorPart (isInternal_projectiveDeg i) (isInternal_idemDeg i M)
  smul_mem {r n a x} ha hx := by
    change x ∈ HomogeneousModuleCat.tensorPart (projectiveDeg i) (idemDeg i M) n at hx
    change a • x ∈ HomogeneousModuleCat.tensorPart (projectiveDeg i) (idemDeg i M) (r + n)
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, q, rfl, v, hv, w, hw, rfl⟩ := hx
      rw [← add_assoc, TensorProduct.smul_tmul']
      exact HomogeneousModuleCat.tmul_mem_tensorPart (SetLike.GradedMul.mul_mem ha hv) hw
    | zero => rw [smul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
    | smul c x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ c hx

/-- A morphism restricted to the `e_i`-parts. -/
def idemPartMap (i : Fin m) {M N : GradedModuleCatB (grading k m)} (f : M ⟶ N) :
    idemPart i M →ₗ[k] idemPart i N where
  toFun x := ⟨f.1 x, by
    change (e i : ZigzagAlgebra k m) • f.1 (x : M) = f.1 (x : M)
    rw [← map_smul, x.2]⟩
  map_add' x y := Subtype.ext (map_add f.1 _ _)
  map_smul' c x := Subtype.ext (f.1.map_smul_of_tower c (x : M))

theorem finite_projectiveTensorObj (i : Fin m) (M : GradedModuleCatB (grading k m))
    (hM : finiteModules k m M) : finiteModules k m (projectiveTensorObj i M) := by
  have : Module.Finite (ZigzagAlgebra k m) M := hM
  have : Module.Finite k M := Module.Finite.trans (ZigzagAlgebra k m) M
  have : Module.Finite k (projectiveIdeal (k := k) i) :=
    Module.Finite.of_injective ((projectiveIdeal (k := k) i).subtype.restrictScalars k)
      Subtype.coe_injective
  have : Module.Finite k (idemPart i M) :=
    Module.Finite.of_injective (idemPart i M).subtype Subtype.coe_injective
  exact Module.Finite.of_restrictScalars_finite k (ZigzagAlgebra k m)
    (projectiveIdeal (k := k) i ⊗[k] idemPart i M)

/-- The linear map `P_i ⊗ₖ e_i M → P_i ⊗ₖ e_i N` of a morphism. -/
def projectiveTensorMap (i : Fin m) {M N : GradedModuleCatB (grading k m)} (f : M ⟶ N) :
    projectiveIdeal (k := k) i ⊗[k] idemPart i M →ₗ[ZigzagAlgebra k m]
      projectiveIdeal (k := k) i ⊗[k] idemPart i N :=
  TensorProduct.AlgebraTensorModule.map LinearMap.id (idemPartMap i f)

theorem projectiveTensorMap_mem (i : Fin m) {M N : GradedModuleCatB (grading k m)} (f : M ⟶ N)
    {n : ℤ} {x : projectiveIdeal (k := k) i ⊗[k] idemPart i M}
    (hx : x ∈ HomogeneousModuleCat.tensorPart (projectiveDeg i) (idemDeg i M) n) :
    projectiveTensorMap i f x ∈
      HomogeneousModuleCat.tensorPart (projectiveDeg i) (idemDeg i N) n := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, q, rfl, v, hv, w, hw, rfl⟩ := hx
    exact HomogeneousModuleCat.tmul_mem_tensorPart hv (f.2 q _ hw)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ c hx

/-- The multiplication map `P_i ⊗ₖ e_i M → M`. -/
def evaluationMap (i : Fin m) (M : GradedModuleCatB (grading k m)) :
    projectiveIdeal (k := k) i ⊗[k] idemPart i M →ₗ[ZigzagAlgebra k m] M :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun (a : projectiveIdeal (k := k) i) =>
        ((a : ZigzagAlgebra k m) • (idemPart i M).subtype : idemPart i M →ₗ[k] M)
      map_add' := fun a b => LinearMap.ext fun x => add_smul _ _ _
      map_smul' := fun c a => LinearMap.ext fun x => mul_smul _ _ _ }

theorem evaluationMap_mem (i : Fin m) (M : GradedModuleCatB (grading k m)) {n : ℤ}
    {x : projectiveIdeal (k := k) i ⊗[k] idemPart i M}
    (hx : x ∈ HomogeneousModuleCat.tensorPart (projectiveDeg i) (idemDeg i M) n) :
    evaluationMap i M x ∈ M.deg n := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, q, rfl, v, hv, w, hw, rfl⟩ := hx
    exact M.smul_mem hv hw
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx =>
    rw [LinearMap.map_smul_of_tower]
    exact (degSubmodule M n).smul_mem c hx

/-- The functor `M ↦ (P_i ⊗ₖ ᵢP) ⊗_A M = P_i ⊗ₖ e_i M` on finitely generated graded modules.

See more: khovanov-functor-valued-tangles p.69
See more: khovanov-seidel, Quivers, Floer cohomology, and braid group actions, §2b
Convention: `ᵢP ⊗_A M` is written as the subspace `e_i M`, to which it is canonically isomorphic. -/
noncomputable def projectiveTensor (i : Fin m) : ModuleCat k m ⥤ ModuleCat k m where
  obj M := ⟨projectiveTensorObj i M.obj, finite_projectiveTensorObj i M.obj M.2⟩
  map {M N} f := ObjectProperty.homMk
    (GradedModuleCatB.ofLinearMap (projectiveTensorMap i f.hom)
      fun _ _ hx => projectiveTensorMap_mem i f.hom hx)
  map_id M := ObjectProperty.hom_ext _ (GradedModuleCatB.hom_ext
    (TensorProduct.AlgebraTensorModule.ext fun v w => rfl))
  map_comp f g := ObjectProperty.hom_ext _ (GradedModuleCatB.hom_ext
    (TensorProduct.AlgebraTensorModule.ext fun v w => rfl))

instance (i : Fin m) : (projectiveTensor (k := k) i).Additive where
  map_add {M N f g} := ObjectProperty.hom_ext _ (GradedModuleCatB.hom_ext
    (TensorProduct.AlgebraTensorModule.ext fun v w =>
      TensorProduct.tmul_add (R := k) (v : projectiveIdeal (k := k) i) (idemPartMap i f.hom w)
        (idemPartMap i g.hom w)))

/-- The multiplication `P_i ⊗ₖ e_i M → M`, natural in `M`: the differential of the complex
`R_i = (P_i ⊗ₖ ᵢP → A)`, tensored with `M`.

See more: khovanov-functor-valued-tangles p.69
See more: khovanov-seidel, Quivers, Floer cohomology, and braid group actions, §2b -/
noncomputable def evaluation (i : Fin m) : projectiveTensor (k := k) i ⟶ 𝟭 (ModuleCat k m) where
  app M := ObjectProperty.homMk
    (GradedModuleCatB.ofLinearMap (evaluationMap i M.obj)
      fun _ _ hx => evaluationMap_mem i M.obj hx)
  naturality M N f := ObjectProperty.hom_ext _ (GradedModuleCatB.hom_ext
    (TensorProduct.AlgebraTensorModule.ext fun (a : projectiveIdeal (k := k) i) x =>
      (map_smul f.hom.1 (a : ZigzagAlgebra k m) (x : M.obj)).symm))

section Exactness

variable (S : ShortComplex (ModuleCat k m))

/-- The first map of a short exact sequence is injective. -/
theorem injective_of_shortExact (hS : S.ShortExact) : Function.Injective S.f.hom.1 := by
  have := (finiteModules k m).preservesMonomorphisms_ι_of_isNormalEpiCategory
  have : Mono S.f := hS.mono_f
  have : Mono S.f.hom := inferInstanceAs (Mono ((finiteModules k m).ι.map S.f))
  exact GradedModuleCatB.injective_of_mono _

/-- The second map of a short exact sequence is surjective. -/
theorem surjective_of_shortExact (hS : S.ShortExact) : Function.Surjective S.g.hom.1 := by
  have := (finiteModules k m).preservesEpimorphisms_ι_of_isNormalMonoCategory
  have : Epi S.g := hS.epi_g
  have : Epi S.g.hom := inferInstanceAs (Epi ((finiteModules k m).ι.map S.g))
  exact GradedModuleCatB.surjective_of_epi_hom _

/-- A short exact sequence is exact on elements. -/
theorem exists_of_shortExact (hS : S.ShortExact) (x : S.X₂.obj) (hx : S.g.hom.1 x = 0) :
    ∃ y, S.f.hom.1 y = x := by
  have : Module.Finite (ZigzagAlgebra k m) S.X₂.obj := S.X₂.2
  let K : ModuleCat k m :=
    ⟨GradedModuleCatB.kernelObj S.g.hom, GradedModuleCatB.finite_kernelObj _⟩
  let ι : K ⟶ S.X₂ := ObjectProperty.homMk (GradedModuleCatB.kernelι S.g.hom)
  have hι : ι ≫ S.g = 0 := ObjectProperty.hom_ext _ (GradedModuleCatB.kernelι_comp _)
  have : Mono S.f := hS.mono_f
  refine ⟨(hS.exact.lift ι hι).hom.1 ⟨x, hx⟩, ?_⟩
  exact congrArg (fun j : K ⟶ S.X₂ => j.hom.1 ⟨x, hx⟩) (hS.exact.lift_f ι hι)

/-- A sequence that is short exact on elements is short exact. -/
theorem shortExact_of_functions (hf : Function.Injective S.f.hom.1)
    (hg : Function.Surjective S.g.hom.1)
    (he : ∀ x, S.g.hom.1 x = 0 → ∃ y, S.f.hom.1 y = x) : S.ShortExact := by
  have hmono : Mono S.f.hom := ⟨fun a b hab => GradedModuleCatB.hom_ext_apply fun x =>
    hf (congrArg (fun j : _ ⟶ S.X₂.obj => j.1 x) hab)⟩
  have : Mono S.f := (finiteModules k m).ι.mono_of_mono_map hmono
  have : Epi S.g := GradedModuleCatB.epi_of_surjective _ hg
  refine ShortComplex.ShortExact.mk (S.exact_of_f_is_kernel ?_)
  refine KernelFork.IsLimit.ofι' _ _ fun {W} g hg' => ?_
  have h := GradedModuleCatB.exists_lift_of_mono S.f.hom g.hom fun x =>
    he _ (congrArg (fun j : W ⟶ S.X₃ => j.hom.1 x) hg')
  exact ⟨ObjectProperty.homMk h.choose, ObjectProperty.hom_ext _ h.choose_spec⟩

/-- Tensoring with `P_i ⊗ₖ ᵢP` carries short exact sequences to short exact sequences. -/
theorem shortExact_projectiveTensor (i : Fin m) (hS : S.ShortExact) :
    (S.map (projectiveTensor i)).ShortExact := by
  let φ := idemPartMap i S.f.hom
  let ψ := idemPartMap i S.g.hom
  have hφ : Function.Injective φ := fun x y h =>
    Subtype.ext (injective_of_shortExact S hS (congrArg Subtype.val h))
  have hψ : Function.Surjective ψ := fun z => by
    obtain ⟨x, hx⟩ := surjective_of_shortExact S hS (z : S.X₃.obj)
    refine ⟨⟨(e i : ZigzagAlgebra k m) • x, ?_⟩, Subtype.ext ?_⟩
    · change (e i : ZigzagAlgebra k m) • (e i : ZigzagAlgebra k m) • x = _
      rw [← mul_smul]
      congr 1
      ext <;> simp [e, arrowAt, Pi.single_apply]
    · change S.g.hom.1 ((e i : ZigzagAlgebra k m) • x) = (z : S.X₃.obj)
      rw [map_smul, hx, z.2]
  have hex : Function.Exact φ ψ := fun y => by
    constructor
    · intro hy
      obtain ⟨x, hx⟩ := exists_of_shortExact S hS (y : S.X₂.obj) (congrArg Subtype.val hy)
      refine ⟨⟨x, injective_of_shortExact S hS ?_⟩, Subtype.ext hx⟩
      rw [map_smul, hx, y.2]
    · rintro ⟨x, rfl⟩
      exact Subtype.ext (congrArg (fun j : S.X₁ ⟶ S.X₃ => j.hom.1 (x : S.X₁.obj)) S.zero)
  refine shortExact_of_functions _
    (Module.Flat.lTensor_preserves_injective_linearMap (M := projectiveIdeal (k := k) i) φ hφ)
    (LinearMap.lTensor_surjective (projectiveIdeal (k := k) i) hψ) fun x hx => ?_
  exact ((lTensor_exact (projectiveIdeal (k := k) i) hex hψ) x).1 hx

instance (i : Fin m) : (projectiveTensor (k := k) i).PreservesHomology :=
  ((Functor.exact_tfae (projectiveTensor (k := k) i)).out 0 2).1
    fun S hS => shortExact_projectiveTensor S i hS

end Exactness

end ZigzagAlgebra
