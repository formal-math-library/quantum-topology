import Canon.Lemmas.FurtherTheory.ZigzagTemperleyLieb
import Canon.Lemmas.GradedModule.Examples
import Canon.Lemmas.Zigzag.Exactness
import Canon.Lemmas.Zigzag.KrullSchmidt
import Canon.Zigzag.Algebra.Sanity
import Canon.Zigzag.ModuleCat.Sanity
import Canon.Zigzag.Modules
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Tests for graded modules over the zigzag algebra

The regular module and the modules on which the algebra acts through one vertex; which elements
lie in `P_i` and `e_i M`; the values of `M ↦ P_i ⊗ₖ e_i M` and of the multiplication on them;
the multiplication is determined by its value on `e_i ⊗ e_i`; the universal property of the
tensor product with the bimodule; shifts of the grading; the values are projective; the
Temperley–Lieb relations of the functors.
-/

namespace ZigzagAlgebra.Sanity

universe u

open CategoryTheory Limits TensorProduct

attribute [local instance] scalarModule
attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts
attribute [local instance] HasBinaryBiproducts.of_hasBinaryProducts

variable {k : Type u} [Field k] {m : ℕ}

/-- As all objects have finite dimension, an injective endomorphism of one is surjective. -/
theorem epi_of_mono_endomorphism (M : ModuleCat k m) (f : M ⟶ M) [Mono f] : Epi f := by
  have : Module.Finite (ZigzagAlgebra k m) M.obj := M.2
  have : IsScalarTower k (ZigzagAlgebra k m) M.obj :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Module.Finite k M.obj := Module.Finite.trans (ZigzagAlgebra k m) M.obj
  have := (finiteModules k m).preservesMonomorphisms_ι_of_isNormalEpiCategory
  have : Mono f.hom := inferInstanceAs (Mono ((finiteModules k m).ι.map f))
  have hi := GradedModuleCatB.injective_of_mono f.hom
  exact GradedModuleCatB.epi_of_surjective _
    ((f.hom.1.restrictScalars k).surjective_of_injective hi)

/-- `P_i` contains the idempotent, the arrows that start at `i` and the loop, and no other
idempotent or arrow. -/
theorem mem_projectiveIdeal_basis (i j : Fin m) (p : ZigzagArrow m) :
    ((e j : ZigzagAlgebra k m) ∈ projectiveIdeal i ↔ j = i) ∧
      ((path p : ZigzagAlgebra k m) ∈ projectiveIdeal i ↔ p.1.2 = i) ∧
      ((X j : ZigzagAlgebra k m) ∈ projectiveIdeal i ↔ j = i) := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · simpa [e, Pi.single_apply] using congrFun (congrArg ZigzagAlgebra.idem h) j
  · change e j * e i = e j
    subst h
    ext <;> simp [e, arrowAt, Pi.single_apply]
  · simpa [e, path, Pi.single_apply] using congrFun (congrArg ZigzagAlgebra.arrow h) p
  · change path p * e i = path p
    ext <;> simp [e, path, arrowAt, Pi.single_apply]
    grind
  · simpa [e, X, arrowAt, Pi.single_apply] using congrFun (congrArg ZigzagAlgebra.loop h) j
  · change X j * e i = X j
    subst h
    ext <;> simp [e, X, arrowAt, Pi.single_apply]

/-- The subspace `e_i M` is the image of `e_i`. -/
theorem mem_idemPart_iff (i : Fin m) (M : GradedModuleCatB (grading k m)) (x : M) :
    x ∈ idemPart i M ↔ ∃ y : M, (e i : ZigzagAlgebra k m) • y = x := by
  refine ⟨fun h => ⟨x, h⟩, fun ⟨y, hy⟩ => ?_⟩
  change (e i : ZigzagAlgebra k m) • x = x
  rw [← hy, ← mul_smul]
  congr 1
  ext <;> simp [e, arrowAt, Pi.single_apply]

/-- The idempotent of another vertex kills a simple module, so its image under the functor is
zero. -/
theorem subsingleton_projectiveTensor_of_ne {i j : Fin m} (h : i ≠ j) :
    Subsingleton ((projectiveTensor i).obj ⟨vertexModule j k, finiteModules_vertexModule j⟩).obj := by
  have h0 : (e i : ZigzagAlgebra k m).idem j = 0 := by simp [e, h.symm]
  have hz : ∀ x : idemPart i (vertexModule (k := k) j k), x = 0 := fun x => by
    have hx := congrArg vertexVal x.2
    rw [smul_vertexModule, h0, zero_mul] at hx
    exact Subtype.ext hx.symm
  have hT : ∀ t : projectiveIdeal (k := k) i ⊗[k] idemPart i (vertexModule (k := k) j k), t = 0 :=
    fun t => by
      induction t with
      | tmul a x => rw [hz x, tmul_zero]
      | zero => rfl
      | add a b ha hb => rw [ha, hb, add_zero]
  exact subsingleton_of_forall_eq 0 hT

/-- The generator of `e_i S_i`. -/
def simpleGen (i : Fin m) : idemPart i (vertexModule (k := k) i k) :=
  ⟨(1 : k), show (e i : ZigzagAlgebra k m).idem i * (1 : k) = 1 by simp [e]⟩

/-- The simple module at `i` goes to `P_i`, with its grading and with the algebra acting from
the left. -/
theorem exists_bijective_projectiveTensor (i : Fin m) :
    ∃ φ : projectiveIdeal (k := k) i →ₗ[ZigzagAlgebra k m]
        ((projectiveTensor i).obj ⟨vertexModule i k, finiteModules_vertexModule i⟩).obj,
      Function.Bijective φ ∧ ∀ (n : ℤ) (a : projectiveIdeal (k := k) i),
        (a : ZigzagAlgebra k m) ∈ grading k m n →
        φ a ∈ ((projectiveTensor i).obj
          ⟨vertexModule i k, finiteModules_vertexModule i⟩).obj.deg n := by
  let φ : projectiveIdeal (k := k) i →ₗ[ZigzagAlgebra k m]
      projectiveIdeal (k := k) i ⊗[k] idemPart i (vertexModule (k := k) i k) :=
    { toFun := fun a => a ⊗ₜ[k] simpleGen i
      map_add' := fun a b => add_tmul a b _
      map_smul' := fun c a => (smul_tmul' c a _).symm }
  have hsmul : ∀ (c : k) (x : vertexModule (k := k) i k),
      vertexVal (c • x) = c * vertexVal x := fun c x => by
    change vertexVal (algebraMap k (ZigzagAlgebra k m) c • x) = _
    rw [smul_vertexModule]
    simp [Algebra.algebraMap_eq_smul_one]
  let val : idemPart i (vertexModule (k := k) i k) →ₗ[k] k :=
    { toFun := fun x => vertexVal (x : vertexModule (k := k) i k)
      map_add' := fun _ _ => rfl
      map_smul' := fun c x => hsmul c x }
  let ψ : projectiveIdeal (k := k) i ⊗[k] idemPart i (vertexModule (k := k) i k) →ₗ[k]
      projectiveIdeal (k := k) i :=
    TensorProduct.lift (((LinearMap.lsmul k (projectiveIdeal (k := k) i)).comp val).flip)
  have hψφ : ∀ a, ψ (φ a) = a := fun a => one_smul k a
  have hφψ : ∀ t, φ (ψ t) = t := fun t => by
    induction t with
    | tmul a x =>
      change (val x • a) ⊗ₜ[k] simpleGen i = a ⊗ₜ[k] x
      rw [smul_tmul]
      congr 1
      refine Subtype.ext ?_
      exact (hsmul (val x) (simpleGen (k := k) i).1).trans (mul_one (val x))
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  refine ⟨φ, Function.bijective_iff_has_inverse.2 ⟨ψ, hψφ, hφψ⟩, fun n a ha => ?_⟩
  have hw : simpleGen (k := k) i ∈ idemDeg i (vertexModule (k := k) i k) 0 :=
    (GradedModule.mem_concentratedAt_self 0 (1 : k) :
      (1 : k) ∈ GradedModule.concentratedAt k 0 0)
  exact (add_zero n) ▸ HomogeneousModuleCat.tmul_mem_tensorPart
    (P := projectiveDeg i) (Q := idemDeg i (vertexModule (k := k) i k)) (p := n) (q := 0) ha hw

/-- Tensors of homogeneous elements have the sum of the degrees. -/
theorem tmul_mem_deg (i : Fin m) (M : ModuleCat k m) {p q : ℤ} (a : projectiveIdeal (k := k) i)
    (x : idemPart i M.obj) (ha : (a : ZigzagAlgebra k m) ∈ grading k m p)
    (hx : (x : M.obj) ∈ M.obj.deg q) :
    (show ((projectiveTensor i).obj M).obj from a ⊗ₜ[k] x) ∈
      ((projectiveTensor i).obj M).obj.deg (p + q) :=
  HomogeneousModuleCat.tmul_mem_tensorPart ha hx

/-- The functor acts on the right factor of the tensors. -/
theorem projectiveTensor_map_tmul (i : Fin m) {M N : ModuleCat k m} (f : M ⟶ N)
    (a : projectiveIdeal (k := k) i) (x : idemPart i M.obj) (y : idemPart i N.obj)
    (hy : (y : N.obj) = f.hom.1 x) :
    ((projectiveTensor i).map f).hom.1 (a ⊗ₜ[k] x) = a ⊗ₜ[k] y := by
  obtain rfl : y = idemPartMap i f.hom x := Subtype.ext hy
  rfl

/-- The evaluation multiplies. -/
theorem evaluation_tmul (i : Fin m) (M : ModuleCat k m) (a : projectiveIdeal (k := k) i)
    (x : idemPart i M.obj) :
    ((evaluation i).app M).hom.1 (a ⊗ₜ[k] x) = (a : ZigzagAlgebra k m) • (x : M.obj) :=
  rfl

/-- On the regular module the evaluation sends `e_i ⊗ e_i` to `e_i`, which is not zero. -/
theorem evaluation_regular (i : Fin m) :
    ∃ t, ((evaluation (k := k) i).app
        ⟨GradedModuleCatB.regular (grading k m), finiteModules_regular⟩).hom.1 t =
      (show GradedModuleCatB.regular (grading k m) from e i) ∧
    (e i : ZigzagAlgebra k m) ≠ 0 := by
  have he : (e i : ZigzagAlgebra k m) * e i = e i := by
    ext <;> simp [e, arrowAt, Pi.single_apply]
  refine ⟨(⟨e i, he⟩ : projectiveIdeal (k := k) i) ⊗ₜ[k]
    (⟨e i, he⟩ : idemPart i (GradedModuleCatB.regular (grading k m))), he, fun h => ?_⟩
  simpa [e] using congrFun (congrArg ZigzagAlgebra.idem h) i

/-- On the simple module at `i` the evaluation is surjective and kills `X_i ⊗ 1`. -/
theorem evaluation_vertexModule (i : Fin m) :
    Function.Surjective ((evaluation (k := k) i).app
      ⟨vertexModule i k, finiteModules_vertexModule i⟩).hom.1 ∧
    ∀ a : projectiveIdeal (k := k) i, (a : ZigzagAlgebra k m) = X i →
      ((evaluation (k := k) i).app ⟨vertexModule i k, finiteModules_vertexModule i⟩).hom.1
        (a ⊗ₜ[k] simpleGen i) = 0 := by
  have he : (e i : ZigzagAlgebra k m) * e i = e i := by
    ext <;> simp [e, arrowAt, Pi.single_apply]
  constructor
  · intro x
    let a : projectiveIdeal (k := k) i := ⟨algebraMap k (ZigzagAlgebra k m) (vertexVal x) * e i, by
      change _ * e i = _
      rw [mul_assoc, he]⟩
    refine ⟨a ⊗ₜ[k] simpleGen i, ?_⟩
    change (a : ZigzagAlgebra k m).idem i * (1 : k) = vertexVal x
    simp [a, e, Algebra.algebraMap_eq_smul_one]
  · intro a ha
    change (a : ZigzagAlgebra k m).idem i * (1 : k) = 0
    simp [ha, X]

/-- The left ideal `P_i` as an object of the category. -/
noncomputable def projectiveObj (i : Fin m) : ModuleCat k m :=
  ⟨{ carrier := projectiveIdeal (k := k) i
     deg := fun n => (projectiveDeg i n).toAddSubgroup
     isInternal := isInternal_projectiveDeg i
     smul_mem := fun ha hx => SetLike.GradedMul.mul_mem ha hx },
    inferInstanceAs (Module.Finite (ZigzagAlgebra k m) (projectiveIdeal (k := k) i))⟩

/-- As morphisms keep degrees, the endomorphisms of `P_i` in the category form a line over `k`:
each is the multiple of the identity by one scalar. -/
theorem endomorphism_projectiveObj (i : Fin m)
    (f : (projectiveObj i : ModuleCat k m) ⟶ projectiveObj i) :
    ∃! c : k, ∀ a : projectiveIdeal (k := k) i,
      (show projectiveIdeal (k := k) i from f.hom.1 a).1 = c • (a : ZigzagAlgebra k m) := by
  have he : (e i : ZigzagAlgebra k m) * e i = e i := by
    ext <;> simp [e, arrowAt, Pi.single_apply]
  let u : projectiveIdeal (k := k) i := ⟨e i, he⟩
  let b : projectiveIdeal (k := k) i := f.hom.1 u
  have hb : (b : ZigzagAlgebra k m) ∈ grading k m 0 := f.hom.2 0 u (e_mem_grading i)
  have hb0 : (b : ZigzagAlgebra k m) = (b : ZigzagAlgebra k m).idem i • e i := by
    refine ZigzagAlgebra.ext ?_ ?_ ?_
    · funext j
      have hbe : (b : ZigzagAlgebra k m) * (e i : ZigzagAlgebra k m) = b := by exact b.2
      have hj := congrFun (congrArg ZigzagAlgebra.idem hbe) j
      by_cases h : j = i
      · subst h
        simp [e]
      · simpa [e, h] using hj.symm
    · simp [(mem_grading.1 hb).2.1 (by decide), e]
    · simp [(mem_grading.1 hb).2.2 (by decide), e]
  refine ⟨(b : ZigzagAlgebra k m).idem i, fun a => ?_, fun c hc => ?_⟩
  rotate_left
  · have h : (b : ZigzagAlgebra k m).idem i = (c • (e i : ZigzagAlgebra k m)).idem i :=
      congrArg (fun x : ZigzagAlgebra k m => x.idem i) (hc u)
    rw [h]
    simp [e]
  have ha : a = (a : ZigzagAlgebra k m) • u := Subtype.ext a.2.symm
  have hfa : f.hom.1 a = (a : ZigzagAlgebra k m) • f.hom.1 u :=
    (congrArg f.hom.1 ha).trans (f.hom.1.map_smul (a : ZigzagAlgebra k m) u)
  refine (congrArg Subtype.val hfa).trans ?_
  change (a : ZigzagAlgebra k m) * (b : ZigzagAlgebra k m) = _
  rw [hb0, mul_smul_comm, a.2]
  simp [e]

/-- Right multiplication by the loop is linear on `P_i` and is no morphism of the category. -/
theorem exists_linearMap_not_morphism (i : Fin m) :
    ∃ g : projectiveIdeal (k := k) i →ₗ[ZigzagAlgebra k m] projectiveIdeal (k := k) i,
      ∀ f : (projectiveObj i : ModuleCat k m) ⟶ projectiveObj i,
        ∃ a, (show projectiveIdeal (k := k) i from f.hom.1 a) ≠ g a := by
  have he : (e i : ZigzagAlgebra k m) * e i = e i := by
    ext <;> simp [e, arrowAt, Pi.single_apply]
  have hX : (X i : ZigzagAlgebra k m) * e i = X i := by
    ext <;> simp [X, e, arrowAt, Pi.single_apply]
  refine ⟨{ toFun := fun a => ⟨(a : ZigzagAlgebra k m) * X i, by
              change (a : ZigzagAlgebra k m) * X i * e i = _
              rw [mul_assoc, hX]⟩
            map_add' := fun a b => Subtype.ext (add_mul _ _ _)
            map_smul' := fun c a => Subtype.ext (mul_assoc _ _ _) },
    fun f => ⟨⟨e i, he⟩, fun h => ?_⟩⟩
  obtain ⟨c, hc, -⟩ := endomorphism_projectiveObj i f
  have h₁ : c • (e i : ZigzagAlgebra k m) = e i * X i :=
    (hc ⟨e i, he⟩).symm.trans (congrArg Subtype.val h)
  simpa [e, X, arrowAt, Pi.single_apply] using congrFun (congrArg ZigzagAlgebra.loop h₁) i

/-- The regular module has dimension `4 m - 2`: one for each idempotent and loop and one for each
of the `2 (m - 1)` arrows. -/
theorem finrank_regular (n : ℕ) :
    Module.finrank k (GradedModuleCatB.regular (grading k (n + 1))).carrier = 4 * n + 2 := by
  refine Eq.trans ?_ (finrank_eq (k := k) n)
  exact LinearEquiv.finrank_eq
    { toFun := fun a => (a : ZigzagAlgebra k (n + 1))
      invFun := fun a => a
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun c a => (Algebra.smul_def c (show ZigzagAlgebra k (n + 1) from a)).symm }

/-- On the regular module the evaluation sends `e_i ⊗ e_i` to `e_i`. -/
theorem evaluation_idem (i : Fin m) (u : projectiveIdeal (k := k) i)
    (v : idemPart i (GradedModuleCatB.regular (grading k m))) (hu : (u : ZigzagAlgebra k m) = e i)
    (hv : (show ZigzagAlgebra k m from v.1) = e i) :
    ((evaluation (k := k) i).app
        ⟨GradedModuleCatB.regular (grading k m), finiteModules_regular⟩).hom.1 (u ⊗ₜ[k] v) =
      (show GradedModuleCatB.regular (grading k m) from e i) := by
  change (u : ZigzagAlgebra k m) * (show ZigzagAlgebra k m from v.1) = e i
  rw [hu, hv, ZigzagAlgebra.e_mul_e]

/-- On the regular module the evaluation sends `(j | i) ⊗ (i | j)` to the loop `X_j`. -/
theorem evaluation_path (i j : Fin m) (hji : (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j)
    (u : projectiveIdeal (k := k) i) (v : idemPart i (GradedModuleCatB.regular (grading k m)))
    (hu : (u : ZigzagAlgebra k m) = path ⟨(j, i), hji⟩)
    (hv : (show ZigzagAlgebra k m from v.1) = path ⟨(i, j), hji.symm⟩) :
    ((evaluation (k := k) i).app
        ⟨GradedModuleCatB.regular (grading k m), finiteModules_regular⟩).hom.1 (u ⊗ₜ[k] v) =
      (show GradedModuleCatB.regular (grading k m) from X j) := by
  change (u : ZigzagAlgebra k m) * (show ZigzagAlgebra k m from v.1) = X j
  rw [hu, hv, path_mul_path, if_pos ⟨rfl, rfl⟩]

/-- The evaluation is the only natural map `P_i ⊗ₖ e_i M → M` that sends `e_i ⊗ e_i` to `e_i` on
the shifts of the regular module. -/
theorem evaluation_unique (i : Fin m) (α : projectiveTensor (k := k) i ⟶ 𝟭 (ModuleCat k m))
    (h : ∀ (a : ℤ) (v : idemPart i ((GradedModuleCatB.regular (grading k m)).shift a)),
      (show ZigzagAlgebra k m from v.1) = e i →
      (α.app ⟨(GradedModuleCatB.regular (grading k m)).shift a,
          finiteModules_shift a finiteModules_regular⟩).hom.1
        (tmulP (e i) (ZigzagAlgebra.e_mul_e i) v) =
      (show GradedModuleCatB.regular (grading k m) from e i)) :
    α = evaluation i := by
  ext1
  ext1 M
  refine projectiveTensor_hom_ext i fun p hp v => ?_
  have key : ∀ (q : ℤ) (w : idemPart i M.obj), (w : M.obj) ∈ M.obj.deg q →
      (α.app M).hom.1 (tmulP (e i) (ZigzagAlgebra.e_mul_e i) w) = (w : M.obj) := by
    intro q w hw
    let φ : (⟨(GradedModuleCatB.regular (grading k m)).shift q,
        finiteModules_shift q finiteModules_regular⟩ : ModuleCat k m) ⟶ M :=
      ObjectProperty.homMk (GradedModuleCatB.ofLinearMap
        (LinearMap.toSpanSingleton (ZigzagAlgebra k m) M.obj w) fun n a ha => by
          have h1 := M.obj.smul_mem (i := n - q) ha hw
          rwa [sub_add_cancel] at h1)
    let v₀ : idemPart i ((GradedModuleCatB.regular (grading k m)).shift q) :=
      ⟨(e i : ZigzagAlgebra k m), ZigzagAlgebra.e_mul_e i⟩
    have hn := congrArg (fun g => g.hom.1 (tmulP (e i) (ZigzagAlgebra.e_mul_e i) v₀)) (α.naturality φ)
    have hv₀ : idemPartMap i φ.hom v₀ = w := Subtype.ext w.2
    change (α.app M).hom.1 (tmulP (e i) (ZigzagAlgebra.e_mul_e i) (idemPartMap i φ.hom v₀)) =
      φ.hom.1 ((α.app _).hom.1 (tmulP (e i) (ZigzagAlgebra.e_mul_e i) v₀)) at hn
    rw [hv₀, h q v₀ rfl] at hn
    exact hn.trans w.2
  have hall : ∀ w : idemPart i M.obj,
      (α.app M).hom.1 (tmulP (e i) (ZigzagAlgebra.e_mul_e i) w) = (w : M.obj) := by
    intro w
    have hw : w ∈ ⨆ n, idemDeg i M.obj n := by
      rw [(isInternal_idemDeg i M.obj).submodule_iSup_eq_top]
      exact Submodule.mem_top
    induction hw using Submodule.iSup_induction' with
    | mem q w hw => exact key q w hw
    | zero => rw [tmulP_zero]; exact map_zero _
    | add x y _ _ hx hy => rw [tmulP_add]; exact (map_add _ _ _).trans (congrArg₂ (· + ·) hx hy)
  have hp' : tmulP p hp v = p • tmulP (e i) (ZigzagAlgebra.e_mul_e i) v := by
    rw [smul_tmulP]
    exact tmulP_congr hp.symm _ _
  rw [hp']
  refine ((α.app M).hom.1.map_smul p _).trans ?_
  rw [hall v]
  refine Eq.trans ?_ (((evaluation i).app M).hom.1.map_smul p _).symm
  exact congrArg (p • ·) v.2.symm

/-- The composite of the functors of two distant vertices vanishes. -/
theorem isZero_projectiveTensor_far {i j : Fin m} (hji : j ≠ i)
    (h : ¬((j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j)) (M : ModuleCat k m) :
    IsZero ((projectiveTensor (k := k) j).obj ((projectiveTensor i).obj M)) :=
  isZero_projectiveTensor_comp hji h M

/-- The functor is tensoring with the bimodule `P_i ⊗ₖ ᵢP` over the algebra: a map on
`P_i × ᵢP × M` that is linear in `P_i`, additive in `M`, balanced over the algebra between `ᵢP` and
`M` and over `k` between `P_i` and `M` factors through `(p, a, x) ↦ p ⊗ (a • x)` in one way. -/
theorem existsUnique_balanced_projectiveTensor (i : Fin m) (M : ModuleCat k m) (W : Type u)
    [AddCommGroup W] [Module (ZigzagAlgebra k m) W]
    (β : {a : ZigzagAlgebra k m // e i * a = a} → M.obj →
      (projectiveIdeal (k := k) i →ₗ[ZigzagAlgebra k m] W))
    (hadd : ∀ a x y, β a (x + y) = β a x + β a y)
    (hbal : ∀ (a b : {a : ZigzagAlgebra k m // e i * a = a}) (r : ZigzagAlgebra k m) (x : M.obj),
      b.1 = a.1 * r → β b x = β a (r • x))
    (hk : ∀ a x p (c : k), β a (algebraMap k (ZigzagAlgebra k m) c • x) p =
      algebraMap k (ZigzagAlgebra k m) c • β a x p) :
    (∀ (a : {a : ZigzagAlgebra k m // e i * a = a}) (x : M.obj), a.1 • x ∈ idemPart i M.obj) ∧
      ∃! g : ((projectiveTensor i).obj M).obj →ₗ[ZigzagAlgebra k m] W,
        ∀ (a : {a : ZigzagAlgebra k m // e i * a = a}) (x : M.obj)
          (p : projectiveIdeal (k := k) i) (y : idemPart i M.obj),
          (y : M.obj) = a.1 • x → g (p ⊗ₜ[k] y) = β a x p := by
  let : Module k W := Module.compHom W (algebraMap k (ZigzagAlgebra k m))
  have : IsScalarTower k (ZigzagAlgebra k m) W :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : SMulCommClass (ZigzagAlgebra k m) k W := SMulCommClass.symm k (ZigzagAlgebra k m) W
  have : IsScalarTower k (ZigzagAlgebra k m) M.obj :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : SMulCommClass (ZigzagAlgebra k m) k M.obj :=
    SMulCommClass.symm k (ZigzagAlgebra k m) M.obj
  let u : {a : ZigzagAlgebra k m // e i * a = a} := ⟨e i, ZigzagAlgebra.e_mul_e i⟩
  let f : projectiveIdeal (k := k) i →ₗ[ZigzagAlgebra k m] idemPart i M.obj →ₗ[k] W :=
    { toFun := fun p =>
        { toFun := fun y => β u y p
          map_add' := fun x y => LinearMap.congr_fun (hadd u x y) p
          map_smul' := fun c y => hk u y p c }
      map_add' := fun p q => LinearMap.ext fun y => map_add (β u y) p q
      map_smul' := fun r p => LinearMap.ext fun y => map_smul (β u y) r p }
  refine ⟨fun a x => show (e i : ZigzagAlgebra k m) • a.1 • x = a.1 • x by rw [smul_smul, a.2],
    TensorProduct.AlgebraTensorModule.lift f, fun a x p y hy => ?_, fun g hg => ?_⟩
  · change β u y p = β a x p
    rw [hy, ← hbal u a a.1 x a.2.symm]
  · exact TensorProduct.AlgebraTensorModule.ext fun p y => hg u y p y y.2.symm

/-- Shifting the grading of a module shifts the grading of its image. -/
theorem nonempty_shift_iso (i : Fin m) (M : ModuleCat k m) (a : ℤ) :
    Nonempty (((projectiveTensor i).obj ⟨M.obj.shift a, M.2⟩).obj ≅
      ((projectiveTensor i).obj M).obj.shift a) :=
  ⟨FurtherTheory.Zigzag.shiftObjIso i a M.obj⟩

/-- The simple module at `i` goes to `P_i` with its grading, in the category. -/
theorem nonempty_projectiveTensor_simple_iso (i : Fin m) :
    Nonempty (projectiveObj (k := k) i ≅
      (projectiveTensor i).obj ⟨vertexModule i k, finiteModules_vertexModule i⟩) := by
  obtain ⟨φ, hφ, hdeg⟩ := exists_bijective_projectiveTensor (k := k) i
  let f : projectiveObj (k := k) i ⟶
      (projectiveTensor i).obj ⟨vertexModule i k, finiteModules_vertexModule i⟩ :=
    ObjectProperty.homMk (GradedModuleCatB.ofLinearMap φ fun n a ha => hdeg n a ha)
  have : Mono f := (finiteModules k m).ι.mono_of_mono_map
    ⟨fun {W} a b hab => GradedModuleCatB.hom_ext_apply fun x =>
      hφ.1 (congrArg (fun j : W ⟶ _ => j.1 x) hab)⟩
  have : Epi f := GradedModuleCatB.epi_of_surjective _ hφ.2
  have : IsIso f := isIso_of_mono_of_epi f
  exact ⟨asIso f⟩

/-- The values of the functor are projective modules, whatever the module. -/
theorem projective_projectiveTensor (i : Fin m) (M : ModuleCat k m) :
    Module.Projective (ZigzagAlgebra k m) ((projectiveTensor i).obj M).obj := by
  have : IsScalarTower k (ZigzagAlgebra k m) M.obj :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Module.Projective (ZigzagAlgebra k m) (projectiveIdeal (k := k) i) :=
    Module.Projective.of_split (projectiveIdeal (k := k) i).subtype
      { toFun := fun a => ⟨a * e i, show a * e i * e i = a * e i by
          rw [mul_assoc, ZigzagAlgebra.e_mul_e]⟩
        map_add' := fun a b => Subtype.ext (add_mul a b (e i))
        map_smul' := fun c a => Subtype.ext (mul_assoc c a (e i)) }
      (LinearMap.ext fun a => Subtype.ext a.2)
  exact inferInstanceAs (Module.Projective (ZigzagAlgebra k m)
    (projectiveIdeal (k := k) i ⊗[k] idemPart i M.obj))

open FurtherTheory.Zigzag in
/-- For the grading by path length `U_i U_i ≅ U_i ⊕ U_i{2}`. -/
theorem nonempty_projectiveTensor_sq (i : Fin m) :
    Nonempty (projectiveTensor (k := k) i ⋙ projectiveTensor i ≅
      projectiveTensor i ⊞ (projectiveTensor i ⋙ shiftBy k m 2)) :=
  ⟨(Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _ shiftByZeroIso.symm ≪≫
    Functor.associator _ _ _ ≪≫ squareIso i 0 2 (zero_add 2) ≪≫
    biprod.mapIso (Functor.isoWhiskerLeft _ shiftByZeroIso ≪≫ Functor.rightUnitor _) (Iso.refl _)⟩

open FurtherTheory.Zigzag in
/-- For neighbours `U_i U_j U_i ≅ U_i{2}`, in the grading by path length. -/
theorem nonempty_projectiveTensor_triple (i j : Fin m)
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    Nonempty (projectiveTensor (k := k) i ⋙ projectiveTensor j ⋙ projectiveTensor i ≅
      projectiveTensor i ⋙ shiftBy k m 2) :=
  ⟨tripleIso i j h⟩

open FurtherTheory.Zigzag in
/-- The functors `F_i = U_i{-1}` square to `F_i{1} ⊕ F_i{-1}`. -/
theorem nonempty_temperleyLieb_sq (i : Fin m) :
    let F := projectiveTensor (k := k) i ⋙ shiftBy k m (-1)
    Nonempty (F ⋙ F ≅ (F ⋙ shiftBy k m 1) ⊞ (F ⋙ shiftBy k m (-1))) :=
  ⟨Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (projectiveTensor (k := k) i) ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (shiftTensorIso i (-1)) _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (shiftByAddIso (-1) (-1) (-2) (by ring))) ≪≫
    squareIso i (-2) 0 (by ring) ≪≫ biprod.braiding _ _ ≪≫
    biprod.mapIso
      (Functor.isoWhiskerLeft _ (shiftByAddIso (-1) 1 0 (by ring)).symm ≪≫
        (Functor.associator _ _ _).symm)
      (Functor.isoWhiskerLeft _ (shiftByAddIso (-1) (-1) (-2) (by ring)).symm ≪≫
        (Functor.associator _ _ _).symm)⟩

open FurtherTheory.Zigzag in
/-- The functors `F_i = U_i{-1}` satisfy `F_i F_j F_i ≅ F_i` for neighbours. -/
theorem nonempty_temperleyLieb_triple (i j : Fin m) (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    let F := fun l => projectiveTensor (k := k) l ⋙ shiftBy k m (-1)
    Nonempty (F i ⋙ F j ⋙ F i ≅ F i) := by
  intro F
  let U : Fin m → ModuleCat k m ⥤ ModuleCat k m := fun l => projectiveTensor l
  let S := shiftBy k m
  have e₂ : U j ⋙ S (-1) ⋙ U i ⋙ S (-1) ≅ (U j ⋙ U i) ⋙ S (-2) :=
    Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (shiftTensorIso i (-1)) _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (shiftByAddIso (-1) (-1) (-2) (by ring))) ≪≫
      (Functor.associator _ _ _).symm
  have e₁ : S (-1) ⋙ U j ⋙ U i ≅ (U j ⋙ U i) ⋙ S (-1) :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (shiftTensorIso j (-1)) _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (shiftTensorIso i (-1)) ≪≫
      (Functor.associator _ _ _).symm
  exact ⟨Functor.isoWhiskerLeft _ (Functor.associator _ _ _) ≪≫
    Functor.associator (U i) (S (-1)) _ ≪≫
    Functor.isoWhiskerLeft (U i) (Functor.isoWhiskerLeft (S (-1)) e₂ ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e₁ _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (shiftByAddIso (-1) (-2) (-3) (by ring))) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (tripleIso i j h) (S (-3)) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (shiftByAddIso 2 (-3) (-1) (by ring))⟩

end ZigzagAlgebra.Sanity
