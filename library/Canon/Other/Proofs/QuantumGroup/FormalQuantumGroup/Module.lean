import Canon.Other.Proofs.Algebra.CompletedRMatrix
import Canon.Other.Proofs.FiniteType.DrinfeldQuantization.Category
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Topologically free modules of the quantum group over formal power series

A topologically free `U_ℏ`-module is `V[[ℏ]]` with operators for the symbols which satisfy the
relations. When the comultiplication and the counit respect the relations, these modules have a
tensor product and a unit; a universal R-matrix, followed by the flip, gives a braiding.

## Main definitions

* `Canon.FormalQuantumGroup.TopologicallyFreeModule`
* `Canon.FormalQuantumGroup.TopologicallyFreeModule.IsBraidedBy`
-/

open scoped TensorProduct
open CategoryTheory

noncomputable section

namespace Canon.FormalQuantumGroup

universe u

variable {I : Type} {k : Type u} [CommRing k] [Algebra ℚ k] (a : I → I → ℤ) (d : I → kˣ)

/-- A topologically free module of `U_ℏ` over `k[[ℏ]]`: a `k`-module `V` and an action of the
symbols on `V[[ℏ]]` by `k[[ℏ]]`-linear maps, given as series of endomorphisms of `V`, which
satisfies the relations.


-/
structure TopologicallyFreeModule where
  /-- The `k`-module `V`. -/
  space : Type u
  [addCommGroup : AddCommGroup space]
  [module : Module k space]
  /-- The action of the symbols. -/
  action : Free I k →ₐ[k] PowerSeries (Module.End k space)
  /-- The relations hold. -/
  rel : ∀ x, Rel d a x → HAdic.extend action x = 0

/-- The comultiplication and the counit on the symbols respect the relations. -/
def IsCompatible : Prop :=
  (∀ x, Rel d a x → HAdic.extend (comul d) x ∈ relationIdeal d a 2) ∧
    ∀ x, Rel d a x → PowerSeries.mapAlgHom (counit I k) x = 0

variable {a d}

namespace TopologicallyFreeModule

instance (X : TopologicallyFreeModule a d) : AddCommGroup X.space := X.addCommGroup

instance (X : TopologicallyFreeModule a d) : Module k X.space := X.module

variable {X Y Z : TopologicallyFreeModule a d}

open FiniteType (LinearSeries.comp LinearSeries.const LinearSeries.Intertwines)

/-- The coefficient of `ℏ^N` in the action of `x`. -/
abbrev actionSeries (X : TopologicallyFreeModule a d) (x : Free I k) (N : ℕ) :
    X.space →ₗ[k] X.space :=
  PowerSeries.coeff N (X.action x)

/-- A morphism: a series of linear maps, that is a `k[[ℏ]]`-linear map `V[[ℏ]] → W[[ℏ]]`, which
commutes with the action.


-/
@[ext]
structure Hom (X Y : TopologicallyFreeModule a d) where
  /-- The coefficient of `ℏ^N`. -/
  series : ℕ → X.space →ₗ[k] Y.space
  /-- Compatibility with the action. -/
  comm (x : Free I k) : LinearSeries.Intertwines (X.actionSeries x) (Y.actionSeries x) series

instance : Category (TopologicallyFreeModule a d) where
  Hom := Hom
  id _ := ⟨LinearSeries.const LinearMap.id, fun _ ↦
    FiniteType.LinearSeries.intertwines_const _ fun _ ↦ rfl⟩
  comp f f' := ⟨LinearSeries.comp f.series f'.series, fun x ↦ (f.comm x).trans (f'.comm x)⟩
  id_comp _ := Hom.ext (FiniteType.LinearSeries.const_comp _ _)
  comp_id _ := Hom.ext (FiniteType.LinearSeries.comp_const _ _)
  assoc _ _ _ := Hom.ext (FiniteType.LinearSeries.comp_assoc _ _ _)

/-- The action of the tensor square of the symbols on `(V ⊗ W)[[ℏ]]`, a factor on each. -/
def pairAction (X Y : TopologicallyFreeModule a d) :
    (⨂[k] _ : Fin 2, Free I k) →ₐ[k] PowerSeries (Module.End k (X.space ⊗[k] Y.space)) :=
  tensorPowerLift
    ![(PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k X.space Y.space)).comp X.action,
      (PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k Y.space X.space)).comp Y.action]
    fun i j h x y ↦ by
      fin_cases i <;> fin_cases j
      · exact absurd rfl h
      · exact FiniteType.TopologicallyFreeModule.commute_rTensor_lTensor _ _
      · exact (FiniteType.TopologicallyFreeModule.commute_rTensor_lTensor _ _).symm
      · exact absurd rfl h

omit [Algebra ℚ k] in
theorem extend_X_pow {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    (φ : A →ₐ[k] PowerSeries B) {N m : ℕ} (hm : m < N) :
    PowerSeries.coeff m (HAdic.extend φ (PowerSeries.X ^ N)) = 0 := by
  rw [HAdic.coeff_extend]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have := Finset.mem_antidiagonal.1 hp
  simp [PowerSeries.coeff_X_pow, show p.1 ≠ N by omega]

omit [Algebra ℚ k] in
theorem extend_legSeries {B : Type*} [Ring B] [Algebra k B] {n : ℕ}
    (φ : (⨂[k] _ : Fin n, Free I k) →ₐ[k] PowerSeries B) (i : Fin n)
    (r : PowerSeries (Free I k)) :
    HAdic.extend φ (legSeries i r) =
      HAdic.extend
        (φ.comp (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin n ↦ Free I k) i)) r := by
  ext N
  simp [HAdic.coeff_extend, legSeries, PowerSeries.mapAlgHom_apply]

omit [Algebra ℚ k] in
theorem extend_mapAlgHom {B C : Type*} [Ring B] [Algebra k B] [Ring C] [Algebra k C]
    (φ : Free I k →ₐ[k] PowerSeries B) (g : B →ₐ[k] C) (r : PowerSeries (Free I k)) :
    HAdic.extend ((PowerSeries.mapAlgHom g).comp φ) r =
      PowerSeries.mapAlgHom g (HAdic.extend φ r) := by
  ext N
  simp [HAdic.coeff_extend, PowerSeries.mapAlgHom_apply]

/-- The action on a tensor square kills the relations placed in either factor. -/
theorem extend_pairAction_eq_zero (X Y : TopologicallyFreeModule a d)
    {u : PowerSeries (⨂[k] _ : Fin 2, Free I k)} (hu : u ∈ relationIdeal d a 2) :
    HAdic.extend (pairAction X Y) u = 0 := by
  refine HAdic.map_eq_zero_of_mem_closedSpan (HAdic.extend (pairAction X Y)).toRingHom ?_
    (fun N m hm ↦ extend_X_pow _ hm) hu
  rintro _ ⟨i, r, hr, rfl⟩
  change HAdic.extend (pairAction X Y) (legSeries i r) = 0
  rw [extend_legSeries]
  have hi : (pairAction X Y).comp
      (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ Free I k) i) =
      ![(PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k X.space Y.space)).comp X.action,
        (PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k Y.space X.space)).comp Y.action] i :=
    AlgHom.ext fun x ↦ by simp [pairAction, -PiTensorProduct.singleAlgHom_apply]
  rw [hi]
  fin_cases i
  · exact (extend_mapAlgHom _ _ r).trans (by rw [X.rel r hr, map_zero])
  · exact (extend_mapAlgHom _ _ r).trans (by rw [Y.rel r hr, map_zero])

/-- The action through the comultiplication kills the relations. -/
theorem extend_comul_action_eq_zero (h : IsCompatible a d) (X Y : TopologicallyFreeModule a d)
    {x : PowerSeries (Free I k)} (hx : Rel d a x) :
    HAdic.extend ((HAdic.extend (pairAction X Y)).comp (comul d)) x = 0 := by
  have : ∀ u : PowerSeries (Free I k),
      HAdic.extend ((HAdic.extend (pairAction X Y)).comp (comul d)) u =
        HAdic.extend (pairAction X Y) (HAdic.extend (comul d) u) := fun u ↦ by
    refine PowerSeries.ext fun N ↦ ?_
    simp only [HAdic.coeff_extend, AlgHom.comp_apply, map_sum, Finset.sum_sigma']
    apply Finset.sum_nbij' (fun ⟨⟨i, _⟩, ⟨l, m⟩⟩ ↦ ⟨(i + l, m), (i, l)⟩)
      (fun ⟨⟨_, j⟩, ⟨l, m⟩⟩ ↦ ⟨(l, m + j), (m, j)⟩) <;>
      aesop (add simp [add_assoc])
  rw [this]
  exact extend_pairAction_eq_zero X Y (h.1 x hx)

/-- The action through the counit kills the relations. -/
theorem extend_counit_action_eq_zero (h : IsCompatible a d) {x : PowerSeries (Free I k)}
    (hx : Rel d a x) :
    HAdic.extend ((constSeries k (Module.End k k)).comp ((Algebra.ofId k _).comp (counit I k))) x =
      0 := by
  ext N
  have hc := congrArg (PowerSeries.coeff N) (h.2 x hx)
  rw [HAdic.coeff_extend, Finset.sum_eq_single (N, 0)]
  · simp [constSeries, PowerSeries.mapAlgHom_apply] at hc ⊢
    simp [hc]
  · intro p hp hne
    have : p.2 ≠ 0 := fun h ↦ hne (Prod.ext (by simpa [h] using Finset.mem_antidiagonal.1 hp) h)
    simp [constSeries, PowerSeries.coeff_C, this]
  · simp

/-- The tensor product, `x` acting through its comultiplication. -/
@[reducible]
def tensor (h : IsCompatible a d) (X Y : TopologicallyFreeModule a d) :
    TopologicallyFreeModule a d where
  space := X.space ⊗[k] Y.space
  action := (HAdic.extend (pairAction X Y)).comp (comul d)
  rel _ hx := extend_comul_action_eq_zero h X Y hx

/-- The trivial module `k[[ℏ]]`, on which the symbols act through the counit. -/
@[reducible]
def unit (h : IsCompatible a d) : TopologicallyFreeModule a d where
  space := k
  action := (constSeries k (Module.End k k)).comp ((Algebra.ofId k _).comp (counit I k))
  rel _ hx := extend_counit_action_eq_zero h hx

omit [Algebra ℚ k] in
/-- Composing with a continuous extension, degree by degree. -/
theorem comp_extend {A B C : Type*} [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
    [Ring A] [Algebra k A] (φ : A →ₐ[k] PowerSeries (Module.End k B)) (f : ℕ → B →ₗ[k] C)
    (u : PowerSeries A) (N : ℕ) :
    LinearSeries.comp (fun M ↦ PowerSeries.coeff M (HAdic.extend φ u)) f N =
      ∑ p ∈ Finset.antidiagonal N,
        LinearSeries.comp (fun M ↦ PowerSeries.coeff M (φ (PowerSeries.coeff p.1 u))) f p.2 := by
  ext v
  simp only [LinearSeries.comp, HAdic.coeff_extend, LinearMap.sum_apply, LinearMap.comp_apply,
    map_sum, Finset.sum_sigma']
  apply Finset.sum_nbij' (fun ⟨⟨j, _⟩, ⟨l, m⟩⟩ ↦ ⟨(l, j + m), (j, m)⟩)
    (fun ⟨⟨l, _⟩, ⟨j, m⟩⟩ ↦ ⟨(j, l + m), (l, m)⟩) <;>
    aesop (add simp [add_assoc, add_left_comm, add_comm])

omit [Algebra ℚ k] in
/-- Composing a continuous extension after a series, degree by degree. -/
theorem extend_comp {A B C : Type*} [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
    [Ring A] [Algebra k A] (φ : A →ₐ[k] PowerSeries (Module.End k C)) (f : ℕ → B →ₗ[k] C)
    (u : PowerSeries A) (N : ℕ) :
    LinearSeries.comp f (fun M ↦ PowerSeries.coeff M (HAdic.extend φ u)) N =
      ∑ p ∈ Finset.antidiagonal N,
        LinearSeries.comp f (fun M ↦ PowerSeries.coeff M (φ (PowerSeries.coeff p.1 u))) p.2 := by
  ext v
  simp only [LinearSeries.comp, HAdic.coeff_extend, LinearMap.sum_apply, LinearMap.comp_apply,
    Finset.sum_sigma']
  apply Finset.sum_nbij' (fun ⟨⟨_, j⟩, ⟨l, m⟩⟩ ↦ ⟨(l, m + j), (m, j)⟩)
    (fun ⟨⟨l, _⟩, ⟨m, j⟩⟩ ↦ ⟨(l + m, j), (l, m)⟩) <;>
    aesop (add simp [add_assoc, add_left_comm, add_comm])

omit [Algebra ℚ k] in
theorem coeff_mul_eq_comp {B : Type*} [AddCommGroup B] [Module k B]
    (s s' : PowerSeries (Module.End k B)) :
    (fun N ↦ PowerSeries.coeff N (s * s')) =
      LinearSeries.comp (fun N ↦ PowerSeries.coeff N s') (fun N ↦ PowerSeries.coeff N s) :=
  funext fun N ↦ by rw [PowerSeries.coeff_mul]; rfl

/-- A series which intertwines the two actions in each factor intertwines the actions of every
series in two factors. -/
theorem intertwines_pairAction {X X' Y Y' : TopologicallyFreeModule a d}
    {f : ℕ → X.space ⊗[k] Y.space →ₗ[k] X'.space ⊗[k] Y'.space}
    (h : ∀ i x, LinearSeries.Intertwines
      (fun N ↦ PowerSeries.coeff N (pairAction X Y
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ Free I k) i x)))
      (fun N ↦ PowerSeries.coeff N (pairAction X' Y'
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ Free I k) i x))) f)
    (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    LinearSeries.Intertwines (fun N ↦ PowerSeries.coeff N (HAdic.extend (pairAction X Y) u))
      (fun N ↦ PowerSeries.coeff N (HAdic.extend (pairAction X' Y') u)) f := by
  have key : ∀ v : ⨂[k] _ : Fin 2, Free I k, LinearSeries.Intertwines
      (fun N ↦ PowerSeries.coeff N (pairAction X Y v))
      (fun N ↦ PowerSeries.coeff N (pairAction X' Y' v)) f := fun v ↦ by
    induction v using PiTensorProduct.induction_on with
    | smul_tprod r x =>
      have hx : PiTensorProduct.tprod k x =
          PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ Free I k) 0 (x 0) *
            PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ Free I k) 1 (x 1) := by
        simp only [PiTensorProduct.singleAlgHom_apply, PiTensorProduct.tprod_mul_tprod]
        congr 1
        funext i
        fin_cases i <;> simp
      have h0 := h 0 (x 0)
      have h1 := h 1 (x 1)
      unfold FiniteType.LinearSeries.Intertwines at h0 h1 ⊢
      simp only [hx, map_smul, map_mul]
      have e : ∀ {B : Type u} [AddCommGroup B] [Module k B] (s : PowerSeries (Module.End k B)),
          (fun N ↦ PowerSeries.coeff N (r • s)) = fun N ↦ r • PowerSeries.coeff N s :=
        fun s ↦ funext fun N ↦ by simp
      rw [e, e]
      have : LinearSeries.comp
            (fun N ↦ PowerSeries.coeff N (pairAction X Y
                (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ Free I k) 0 (x 0)) *
              pairAction X Y
              (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ Free I k) 1 (x 1)))) f =
          LinearSeries.comp f
            (fun N ↦ PowerSeries.coeff N (pairAction X' Y'
                (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ Free I k) 0 (x 0)) *
              pairAction X' Y'
              (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ Free I k) 1 (x 1)))) := by
        rw [coeff_mul_eq_comp, coeff_mul_eq_comp, FiniteType.LinearSeries.comp_assoc, h0,
          ← FiniteType.LinearSeries.comp_assoc, h1, FiniteType.LinearSeries.comp_assoc]
      funext N
      have hN := congrFun this N
      simp only [FiniteType.LinearSeries.comp, LinearMap.comp_smul, LinearMap.smul_comp,
        ← Finset.smul_sum] at hN ⊢
      rw [hN]
    | add x y hx hy =>
      unfold FiniteType.LinearSeries.Intertwines at hx hy ⊢
      have e : ∀ (s t : ℕ → Module.End k (X.space ⊗[k] Y.space)),
          (fun N ↦ s N + t N) = s + t := fun s t ↦ rfl
      simp only [map_add]
      exact (FiniteType.LinearSeries.add_comp _ _ _).trans
        ((congrArg₂ (· + ·) hx hy).trans (FiniteType.LinearSeries.comp_add _ _ _).symm)
  funext N
  rw [comp_extend, extend_comp]
  exact Finset.sum_congr rfl fun p _ ↦ congrFun (key _) p.2

/-- Tensoring on the left keeps a series intertwining. -/
theorem intertwines_lTensor (Z : TopologicallyFreeModule a d) (f : X ⟶ Y)
    (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    LinearSeries.Intertwines (fun N ↦ PowerSeries.coeff N (HAdic.extend (pairAction Z X) u))
      (fun N ↦ PowerSeries.coeff N (HAdic.extend (pairAction Z Y) u))
      fun N ↦ (f.series N).lTensor Z.space :=
  intertwines_pairAction (fun i y ↦ by
    simp only [pairAction, tensorPowerLift_single]
    fin_cases i <;>
      simp [-PiTensorProduct.singleAlgHom_apply, PowerSeries.mapAlgHom_apply]
    · exact (FiniteType.LinearSeries.comp_lTensor_rTensor _ _).symm
    · exact (FiniteType.LinearSeries.comp_lTensor _ _).trans
        ((congrArg (fun (t : ℕ → X.space →ₗ[k] Y.space) N ↦ (t N).lTensor Z.space)
          (f.comm y)).trans (FiniteType.LinearSeries.comp_lTensor _ _).symm)) u

/-- Tensoring on the right keeps a series intertwining. -/
theorem intertwines_rTensor (f : X ⟶ Y) (Z : TopologicallyFreeModule a d)
    (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    LinearSeries.Intertwines (fun N ↦ PowerSeries.coeff N (HAdic.extend (pairAction X Z) u))
      (fun N ↦ PowerSeries.coeff N (HAdic.extend (pairAction Y Z) u))
      fun N ↦ (f.series N).rTensor Z.space :=
  intertwines_pairAction (fun i y ↦ by
    simp only [pairAction, tensorPowerLift_single]
    fin_cases i <;>
      simp [-PiTensorProduct.singleAlgHom_apply, PowerSeries.mapAlgHom_apply]
    · exact (FiniteType.LinearSeries.comp_rTensor _ _).trans
        ((congrArg (fun (t : ℕ → X.space →ₗ[k] Y.space) N ↦ (t N).rTensor Z.space)
          (f.comm y)).trans (FiniteType.LinearSeries.comp_rTensor _ _).symm)
    · exact FiniteType.LinearSeries.comp_lTensor_rTensor _ _) u

/-- A morphism tensored on the left with an object. -/
def whiskerLeft (h : IsCompatible a d) (Z : TopologicallyFreeModule a d) (f : X ⟶ Y) :
    tensor h Z X ⟶ tensor h Z Y :=
  ⟨fun N ↦ (f.series N).lTensor Z.space, fun x ↦ intertwines_lTensor Z f (comul d x)⟩

/-- A morphism tensored on the right with an object. -/
def whiskerRight (h : IsCompatible a d) (f : X ⟶ Y) (Z : TopologicallyFreeModule a d) :
    tensor h X Z ⟶ tensor h Y Z :=
  ⟨fun N ↦ (f.series N).rTensor Z.space, fun x ↦ intertwines_rTensor f Z (comul d x)⟩

/-- The map `(V ⊗ W)[[ℏ]] → (W ⊗ V)[[ℏ]]` given by the action of `R` followed by the flip. -/
def braidingSeries (X Y : TopologicallyFreeModule a d)
    (R : PowerSeries (⨂[k] _ : Fin 2, Free I k)) (N : ℕ) :
    X.space ⊗[k] Y.space →ₗ[k] Y.space ⊗[k] X.space :=
  (TensorProduct.comm k X.space Y.space).toLinearMap.comp
    (PowerSeries.coeff N (HAdic.extend (pairAction X Y) R))

/-- The monoidal and braided structure `(M, B)` on topologically free `U_ℏ`-modules is that of the
comultiplication and the R-matrix `R`: the tensor product is `(V ⊗ W)[[ℏ]]` with the action through
the comultiplication, the unit is `k[[ℏ]]` with the counit, the associativity and unit
isomorphisms are the standard identifications, `R` satisfies the axioms of a universal R-matrix
and the braiding is `R` followed by the flip.


-/
def IsBraidedBy (R : PowerSeries (⨂[k] _ : Fin 2, Free I k))
    (M : MonoidalCategory (TopologicallyFreeModule a d))
    (B : @BraidedCategory (TopologicallyFreeModule a d) _ M) : Prop :=
  ∃ (h : IsCompatible a d)
    (α : ∀ X Y Z : TopologicallyFreeModule a d,
      tensor h (tensor h X Y) Z ≅ tensor h X (tensor h Y Z))
    (lu : ∀ X : TopologicallyFreeModule a d, tensor h (unit h) X ≅ X)
    (ru : ∀ X : TopologicallyFreeModule a d, tensor h X (unit h) ≅ X)
    (c : ∀ X Y : TopologicallyFreeModule a d, tensor h X Y ≅ tensor h Y X),
    (∀ X Y Z, (α X Y Z).hom.series =
      LinearSeries.const (TensorProduct.assoc k X.space Y.space Z.space).toLinearMap) ∧
    (∀ X, (lu X).hom.series = LinearSeries.const (TensorProduct.lid k X.space).toLinearMap) ∧
    (∀ X, (ru X).hom.series = LinearSeries.const (TensorProduct.rid k X.space).toLinearMap) ∧
    HAdic.IsUniversalRMatrix (relationIdeal d a) (comul d) R ∧
    (∀ X Y, (c X Y).hom.series = braidingSeries X Y R) ∧
    M.toMonoidalCategoryStruct =
      { tensorObj := tensor h
        whiskerLeft := fun Z _ _ f ↦ whiskerLeft h Z f
        whiskerRight := fun f Z ↦ whiskerRight h f Z
        tensorUnit := unit h
        associator := α
        leftUnitor := lu
        rightUnitor := ru } ∧
    ∀ X Y, HEq (B.braiding X Y) (c X Y)

end TopologicallyFreeModule

end Canon.FormalQuantumGroup

end
