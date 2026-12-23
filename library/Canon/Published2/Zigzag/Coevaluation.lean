/-
The coevaluation of the functors `M ↦ P_i ⊗ₖ e_i M` over the zigzag algebra.
-/
import Canon.GradedModule.Shift
import Canon.Lemmas.Links2.Zigzag.Products
import Canon.Zigzag.Modules

/-!
# The coevaluation of the functors `P_i ⊗ₖ e_i -`

For a vertex `i` of the chain the functor `M ↦ P_i ⊗ₖ e_i M` on graded modules over the zigzag
algebra has, besides the multiplication to `M`, a natural map from `M`.  It raises degrees by two,
so that its target is the functor with the grading shifted down by two.  The cone of the
multiplication gives a generator of the braid group action on the derived category, and the cone of
the coevaluation its inverse.

## Main definitions

* `Published2.Zigzag.gradingShift a`: the functor `M ↦ M{a}`.
* `Published2.Zigzag.shiftedTensor i`: the functor `M ↦ (P_i ⊗ₖ e_i M){-2}`.
* `Published2.Zigzag.coevaluationMap i M`: the linear map `M → P_i ⊗ₖ e_i M`.
* `Published2.Zigzag.coevaluation i`: the natural transformation of these maps.
-/

universe u

open CategoryTheory TensorProduct ZigzagAlgebra

noncomputable section

namespace Published2.Zigzag

variable {k : Type u} [Field k] {m : ℕ}

variable (k m) in
/-- The functor `M ↦ M{a}` on finitely generated graded modules over the zigzag algebra, which
**shifts the grading upwards by `a`**: an element of degree `n` of `M` has degree `n + a` in `M{a}`.

See more: khovanov-seidel-quivers-floer-cohomology p.10
See more: khovanov-functor-valued-tangles p.69 -/
def gradingShift (a : ℤ) : ZigzagAlgebra.ModuleCat k m ⥤ ZigzagAlgebra.ModuleCat k m :=
  ObjectProperty.lift _ ((finiteModules k m).ι ⋙ shiftFunctor (GradedModuleCatB (grading k m)) a)
    fun M => M.2

/-- The functor `M ↦ (P_i ⊗ₖ e_i M){-2}` on finitely generated graded modules over the zigzag
algebra.

See more: khovanov-seidel-quivers-floer-cohomology p.13
See more: khovanov-functor-valued-tangles p.69
Convention: graded by the length of paths; in the grading of the source the shift is by `-1`. -/
def shiftedTensor (i : Fin m) : ZigzagAlgebra.ModuleCat k m ⥤ ZigzagAlgebra.ModuleCat k m :=
  projectiveTensor i ⋙ gradingShift k m (-2)

attribute [local instance] scalarModule

local instance (M : GradedModuleCatB (grading k m)) : IsScalarTower k (ZigzagAlgebra k m) M :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

local instance (M : GradedModuleCatB (grading k m)) : SMulCommClass (ZigzagAlgebra k m) k M :=
  SMulCommClass.symm k (ZigzagAlgebra k m) M

variable (i : Fin m) (M : GradedModuleCatB (grading k m))

/-- An element `a` with `e_i a = a` carries a module to its `e_i`-part. -/
private def act {a : ZigzagAlgebra k m} (h : e i * a = a) : M →ₗ[k] idemPart i M where
  toFun x := ⟨a • x, by
    change (e i : ZigzagAlgebra k m) • a • x = a • x
    rw [← mul_smul, h]⟩
  map_add' x y := Subtype.ext (smul_add a x y)
  map_smul' c x := Subtype.ext (smul_comm a c x)

/-- The **coevaluation** `M → P_i ⊗ₖ e_i M` of a graded module over the zigzag algebra, the linear
map

`x ↦ e_i ⊗ X_i x + X_i ⊗ e_i x + ∑ j, (j | i) ⊗ (i | j) x`,

in which `j` runs through the neighbours of `i`.

See more: khovanov-seidel-quivers-floer-cohomology p.12
See more: khovanov-functor-valued-tangles p.69
Convention: the source adds a vertex `0` to the chain; without it the sum is over the neighbours of `i` in the chain. -/
def coevaluationMap : M →ₗ[ZigzagAlgebra k m] projectiveIdeal (k := k) i ⊗[k] idemPart i M where
  toFun x := ⟨e i, e_mul_self i⟩ ⊗ₜ act i M (e_mul_X i) x +
    ⟨X i, X_mul_e i⟩ ⊗ₜ act i M (e_mul_self i) x +
    ∑ j : {j : Fin m // (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j},
      ⟨path ⟨(j, i), j.2⟩, path_mul_e j⟩ ⊗ₜ act i M (e_mul_path j) x
  map_add' x y := by
    simp only [map_add, tmul_add, Finset.sum_add_distrib]
    abel
  map_smul' a x := by
    have hX : act i M (e_mul_X i) (a • x) = a.idem i • act i M (e_mul_X i) x := by
      refine Subtype.ext ?_
      change (X i : ZigzagAlgebra k m) • a • x = a.idem i • (X i : ZigzagAlgebra k m) • x
      rw [← mul_smul, X_mul, smul_assoc]
    have he : act i M (e_mul_self i) (a • x) = a.idem i • act i M (e_mul_self i) x +
        a.loop i • act i M (e_mul_X i) x +
        ∑ j : Nbr i, a.arrow ⟨(i, j), j.2.symm⟩ • act i M (e_mul_path j) x := by
      refine Subtype.ext ?_
      change (e i : ZigzagAlgebra k m) • a • x = _
      rw [← mul_smul, e_mul]
      simp [add_smul, Finset.sum_smul]
      rfl
    have hp (j : Nbr i) : act i M (e_mul_path j) (a • x) = a.idem j • act i M (e_mul_path j) x +
        a.arrow ⟨(j, i), j.2⟩ • act i M (e_mul_X i) x := by
      refine Subtype.ext ?_
      change (path ⟨(i, j), j.2.symm⟩ : ZigzagAlgebra k m) • a • x = _
      rw [← mul_smul, path_mul, add_smul, smul_assoc, smul_assoc]
      rfl
    have he' : a • (⟨e i, e_mul_self i⟩ : projectiveIdeal (k := k) i) =
        a.idem i • ⟨e i, e_mul_self i⟩ + a.loop i • ⟨X i, X_mul_e i⟩ +
        ∑ j : Nbr i, a.arrow ⟨(j, i), j.2⟩ • ⟨path ⟨(j, i), j.2⟩, path_mul_e j⟩ := by
      refine Subtype.ext ?_
      simp [mul_e]
    have hX' : a • (⟨X i, X_mul_e i⟩ : projectiveIdeal (k := k) i) =
        a.idem i • ⟨X i, X_mul_e i⟩ := Subtype.ext (mul_X a i)
    have hp' (j : Nbr i) : a • (⟨path ⟨(j, i), j.2⟩, path_mul_e j⟩ : projectiveIdeal (k := k) i) =
        a.idem j • ⟨path ⟨(j, i), j.2⟩, path_mul_e j⟩ +
          a.arrow ⟨(i, j), j.2.symm⟩ • ⟨X i, X_mul_e i⟩ := Subtype.ext (mul_path a j)
    simp only [RingHom.id_apply, hX, he, hp, smul_add, Finset.smul_sum, smul_tmul', he', hX', hp',
      add_tmul, tmul_add, tmul_smul, tmul_sum, sum_tmul, Finset.sum_add_distrib]
    abel

/-- The loops have degree two. -/
private theorem X_mem_grading : (X i : ZigzagAlgebra k m) ∈ grading k m 2 :=
  ⟨fun _ => rfl, fun _ => rfl, fun h => absurd rfl h⟩

/-- The arrows have degree one. -/
private theorem path_mem_grading (p : ZigzagArrow m) :
    (path p : ZigzagAlgebra k m) ∈ grading k m 1 :=
  ⟨fun _ => rfl, fun h => absurd rfl h, fun _ => rfl⟩

/-- The coevaluation raises degrees by two. -/
private theorem coevaluationMap_mem {n : ℤ} {x : M} (hx : x ∈ M.deg n) : coevaluationMap i M x ∈
    HomogeneousModuleCat.tensorPart (projectiveDeg i) (idemDeg i M) (n + 2) := by
  have h {a b : ZigzagAlgebra k m} (ha : a * e i = a) (hb : e i * b = b) (p q : ℤ)
      (hap : a ∈ grading k m p) (hbq : b ∈ grading k m q) (hpq : p + q = 2) :
      (⟨a, ha⟩ : projectiveIdeal (k := k) i) ⊗ₜ[k] act i M hb x ∈
        HomogeneousModuleCat.tensorPart (projectiveDeg i) (idemDeg i M) (n + 2) := by
    rw [← hpq, add_comm, add_assoc]
    exact HomogeneousModuleCat.tmul_mem_tensorPart hap (M.smul_mem hbq hx)
  exact add_mem (add_mem (h _ _ 0 2 (e_mem_grading i) (X_mem_grading i) rfl)
    (h _ _ 2 0 (X_mem_grading i) (e_mem_grading i) rfl))
    (sum_mem fun j _ => h _ _ 1 1 (path_mem_grading _) (path_mem_grading _) rfl)

/-- The **coevaluation** as a natural transformation from the identity to the functor
`M ↦ (P_i ⊗ₖ e_i M){-2}`.

See more: khovanov-seidel-quivers-floer-cohomology p.13
See more: khovanov-functor-valued-tangles p.69 -/
def coevaluation : 𝟭 (ZigzagAlgebra.ModuleCat k m) ⟶ shiftedTensor i where
  app M := ObjectProperty.homMk ⟨coevaluationMap i M.obj, fun n x hx => by
    change _ ∈ HomogeneousModuleCat.tensorPart (projectiveDeg i) (idemDeg i M.obj) (n - -2)
    rw [sub_neg_eq_add]
    exact coevaluationMap_mem i M.obj hx⟩
  naturality M N f := ObjectProperty.hom_ext _ <| GradedModuleCatB.hom_ext_apply fun x => by
    change coevaluationMap i N.obj (f.hom.1 x) =
      projectiveTensorMap i f.hom (coevaluationMap i M.obj x)
    have h {a : ZigzagAlgebra k m} (ha : e i * a = a) (p : projectiveIdeal (k := k) i) :
        projectiveTensorMap i f.hom (p ⊗ₜ act i M.obj ha x) = p ⊗ₜ act i N.obj ha (f.hom.1 x) :=
      congrArg (p ⊗ₜ[k] ·) (Subtype.ext (map_smul f.hom.1 a x))
    simp only [coevaluationMap, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sum, h]

end Published2.Zigzag
