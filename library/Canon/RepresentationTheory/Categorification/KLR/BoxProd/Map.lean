import Canon.RepresentationTheory.Categorification.KLR.BoxProd
import Canon.RepresentationTheory.Categorification.KLR.EmptyModule

noncomputable section

open CategoryTheory TensorProduct QuiverHecke

universe v

namespace SimpleGraph

variable {I : Type*} {G : SimpleGraph I} {k : Type*} [CommRing k] {ν ν' : I →₀ ℕ}

namespace GradedKlrModule

section Map

variable {M M' M'' : G.GradedKlrModule.{v} k ν} {N N' N'' : G.GradedKlrModule.{v} k ν'}

/-- The `k`-linear map `f ⊗ g : M ⊗[k] N → M′ ⊗[k] N′` underlying `f ⊠ g`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36 (`[Ind](x₁, x₂)`), and §2.6, Lemma 2.20, pdf p. 34 (`M ⊗ N`).

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
def boxProdMapLin (f : M ⟶ M') (g : N ⟶ N') :
    M.carrier ⊗[k] N.carrier →ₗ[k] M'.carrier ⊗[k] N'.carrier :=
  TensorProduct.map (f.hom.restrictScalars k) (g.hom.restrictScalars k)

/-- On a pure tensor, `(f ⊗ g)(m ⊗ n) = f m ⊗ g n`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem boxProdMapLin_tmul (f : M ⟶ M') (g : N ⟶ N') (m : M.carrier) (n : N.carrier) :
    boxProdMapLin f g (m ⊗ₜ[k] n) = f.hom m ⊗ₜ[k] g.hom n :=
  TensorProduct.map_tmul _ _ m n

/-- On pure tensors, `(a ⊗ b)` acts on `M ⊗[k] N` by `am ⊗ bn`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
Lemma 2.20, pdf p. 34.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem boxAct_tmul_tmul (M : G.GradedKlrModule.{v} k ν) (N : G.GradedKlrModule.{v} k ν')
    (a : G.KlrHull k ν.degree) (b : G.KlrHull k ν'.degree) (m : M.carrier) (n : N.carrier) :
    boxAct M N (a ⊗ₜ[k] b) (m ⊗ₜ[k] n) = (a • m) ⊗ₜ[k] (b • n) := by
  rw [boxAct, Algebra.TensorProduct.lift_tmul, Module.End.mul_apply, boxActR_tmul, boxActL_tmul]

/-- `f ⊗ g` commutes with the action of `R(ν) ⊗ R(ν′)`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35 (`R(ν) ⊗ R(ν′)-mod`).

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem boxProdMapLin_boxAct (f : M ⟶ M') (g : N ⟶ N') (z : G.KlrPairHull k ν ν')
    (x : M.carrier ⊗[k] N.carrier) :
    boxProdMapLin f g (boxAct M N z x) = boxAct M' N' z (boxProdMapLin f g x) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | tmul a b =>
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul m n =>
      rw [boxAct_tmul_tmul, boxProdMapLin_tmul, boxProdMapLin_tmul, boxAct_tmul_tmul,
        LinearMap.map_smul, LinearMap.map_smul]
    | add x y hx hy => simp only [map_add, hx, hy]
  | add z z' hz hz' => rw [map_add, LinearMap.add_apply, map_add, hz, hz', map_add,
      LinearMap.add_apply]

/-- `f ⊗ g` carries the part of degree `d` of `M ⊠ N` into that of `M′ ⊠ N′`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem boxProdMapLin_mem (f : M ⟶ M') (g : N ⟶ N') (d : ℤ) (x : M.carrier ⊗[k] N.carrier)
    (hx : x ∈ boxGrading M N d) : boxProdMapLin f g x ∈ boxGrading M' N' d := by
  have key : boxGrading M N d ≤ (boxGrading M' N' d).comap (boxProdMapLin f g) := by
    refine iSup_le fun p => iSup_le fun hp => ?_
    rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul m n =>
      show boxProdMapLin f g ((m : M.carrier) ⊗ₜ[k] (n : N.carrier)) ∈ boxGrading M' N' d
      rw [boxProdMapLin_tmul]
      exact tmul_mem_boxGrading M' N' hp (f.map_mem _ _ m.2) (g.map_mem _ _ n.2)
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  exact key hx

/-- **The morphism part of `⊠`**: `f ⊠ g : M ⊠ N ⟶ M′ ⊠ N′`, `m ⊗ n ↦ f m ⊗ g n`, a
grading-preserving map of graded `R(ν) ⊗ R(ν′)`-modules.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36 (`[Ind](x₁, x₂)`: the pair enters `Ind` as `P ⊗ Q`), and §2.6, Lemma 2.20, pdf p. 34.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
def boxProdMap (f : M ⟶ M') (g : N ⟶ N') : M.boxProd N ⟶ M'.boxProd N' where
  hom :=
    { toFun := boxProdMapLin f g
      map_add' := map_add _
      map_smul' := fun z x => boxProdMapLin_boxAct f g z x }
  map_mem := boxProdMapLin_mem f g

/-- `(f ⊠ g)(m ⊗ n) = f m ⊗ g n`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem boxProdMap_tmul (f : M ⟶ M') (g : N ⟶ N') (m : M.carrier) (n : N.carrier) :
    (boxProdMap f g).hom (show (M.boxProd N).carrier from m ⊗ₜ[k] n) =
      (show (M'.boxProd N').carrier from f.hom m ⊗ₜ[k] g.hom n) :=
  boxProdMapLin_tmul f g m n

/-- `id ⊠ id = id`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem boxProdMap_id (M : G.GradedKlrModule.{v} k ν) (N : G.GradedKlrModule.{v} k ν') :
    boxProdMap (𝟙 M) (𝟙 N) = 𝟙 (M.boxProd N) := by
  refine GradedKlrPairModule.Hom.ext (LinearMap.ext fun x => ?_)
  change boxProdMapLin (𝟙 M) (𝟙 N) x = x
  induction x using TensorProduct.induction_on with
  | zero => exact map_zero _
  | tmul m n => exact boxProdMapLin_tmul _ _ m n
  | add x y hx hy => rw [map_add, hx, hy]

/-- `(f' ∘ f) ⊠ (g' ∘ g) = (f' ⊠ g') ∘ (f ⊠ g)`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem boxProdMap_comp (f : M ⟶ M') (f' : M' ⟶ M'') (g : N ⟶ N') (g' : N' ⟶ N'') :
    boxProdMap (f ≫ f') (g ≫ g') = boxProdMap f g ≫ boxProdMap f' g' := by
  refine GradedKlrPairModule.Hom.ext (LinearMap.ext fun x => ?_)
  change boxProdMapLin (f ≫ f') (g ≫ g') x = boxProdMapLin f' g' (boxProdMapLin f g x)
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul m n =>
    rw [boxProdMapLin_tmul, boxProdMapLin_tmul, boxProdMapLin_tmul]
    rfl
  | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]

/-- `⊠` is additive in the first variable: if `f = f₁ + f₂` on the underlying maps, then
`f ⊠ g = f₁ ⊠ g + f₂ ⊠ g` on the underlying maps.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem boxProdMap_add_left (f f₁ f₂ : M ⟶ M') (hf : f.hom = f₁.hom + f₂.hom) (g : N ⟶ N') :
    (boxProdMap f g).hom = (boxProdMap f₁ g).hom + (boxProdMap f₂ g).hom := by
  refine LinearMap.ext fun x => ?_
  change boxProdMapLin f g x = boxProdMapLin f₁ g x + boxProdMapLin f₂ g x
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, add_zero]
  | tmul m n =>
    rw [boxProdMapLin_tmul, boxProdMapLin_tmul, boxProdMapLin_tmul, hf, LinearMap.add_apply,
      add_tmul]
  | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]; abel

/-- `⊠` is additive in the second variable: if `g = g₁ + g₂` on the underlying maps, then
`f ⊠ g = f ⊠ g₁ + f ⊠ g₂` on the underlying maps.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem boxProdMap_add_right (f : M ⟶ M') (g g₁ g₂ : N ⟶ N') (hg : g.hom = g₁.hom + g₂.hom) :
    (boxProdMap f g).hom = (boxProdMap f g₁).hom + (boxProdMap f g₂).hom := by
  refine LinearMap.ext fun x => ?_
  change boxProdMapLin f g x = boxProdMapLin f g₁ x + boxProdMapLin f g₂ x
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, add_zero]
  | tmul m n =>
    rw [boxProdMapLin_tmul, boxProdMapLin_tmul, boxProdMapLin_tmul, hg, LinearMap.add_apply,
      tmul_add]
  | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]; abel

variable (G k ν ν') in
/-- **`⊠` as a bifunctor** `R(ν)-mod × R(ν′)-mod ⥤ R(ν)⊗R(ν′)-mod` (graded modules, all of them:
no finiteness and no projectivity is asked here).
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36 (`[Ind](x₁, x₂)`), and §2.6, Lemma 2.20, pdf p. 34 (`M ⊗ N`).

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
def boxProdFunctor :
    G.GradedKlrModule.{v} k ν × G.GradedKlrModule.{v} k ν' ⥤ G.GradedKlrPairModule.{v} k ν ν' where
  obj X := X.1.boxProd X.2
  map f := boxProdMap f.1 f.2
  map_id X := boxProdMap_id X.1 X.2
  map_comp f g := boxProdMap_comp f.1 g.1 f.2 g.2

end Map

section Shift

variable (M : G.GradedKlrModule.{v} k ν) (N : G.GradedKlrModule.{v} k ν')

/-- The grading of `M{a} ⊠ N` is that of `M ⊠ N` moved up by `a`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
eq. (2.41), pdf p. 25 (`{a}`), and §3.1, pdf p. 35 (Proposition 3.1: `ℤ[q,q⁻¹]`-algebras).

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem boxGrading_shift_left (a d : ℤ) :
    boxGrading (M.shift a) N d = boxGrading M N (d - a) := by
  apply le_antisymm
  · refine iSup_le fun p => iSup_le fun hp => ?_
    rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | tmul m n => exact tmul_mem_boxGrading M N (a := p.1 - a) (by omega) m.2 n.2
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  · refine iSup_le fun p => iSup_le fun hp => ?_
    rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | tmul m n =>
      exact tmul_mem_boxGrading (M.shift a) N (a := p.1 + a) (by omega)
        (show m.1 ∈ M.grading (p.1 + a - a) by simp [m.2]) n.2
    | add x y hx hy => rw [map_add]; exact add_mem hx hy

/-- The grading of `M ⊠ N{b}` is that of `M ⊠ N` moved up by `b`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
eq. (2.41), pdf p. 25 (`{a}`), and §3.1, pdf p. 35 (Proposition 3.1: `ℤ[q,q⁻¹]`-algebras).

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem boxGrading_shift_right (b d : ℤ) :
    boxGrading M (N.shift b) d = boxGrading M N (d - b) := by
  apply le_antisymm
  · refine iSup_le fun p => iSup_le fun hp => ?_
    rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | tmul m n => exact tmul_mem_boxGrading M N (b := p.2 - b) (by omega) m.2 n.2
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  · refine iSup_le fun p => iSup_le fun hp => ?_
    rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | tmul m n =>
      exact tmul_mem_boxGrading M (N.shift b) (b := p.2 + b) (by omega) m.2
        (show n.1 ∈ N.grading (p.2 + b - b) by simp [n.2])
    | add x y hx hy => rw [map_add]; exact add_mem hx hy

/-- **`M{a} ⊠ N ≅ (M ⊠ N){a}`**, the identity on `M ⊗[k] N`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
eq. (2.41), pdf p. 25, and §3.1, pdf p. 35 (Proposition 3.1: `ℤ[q,q⁻¹]`-algebras).

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
def boxProdShiftLeftIso (a : ℤ) : (M.shift a).boxProd N ≅ (M.boxProd N).shift a where
  hom :=
    { hom := { toFun := fun x => x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      map_mem := fun d x hx => by
        show x ∈ boxGrading M N (d - a)
        rw [← boxGrading_shift_left]
        exact hx }
  inv :=
    { hom := { toFun := fun x => x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      map_mem := fun d x hx => by
        show x ∈ boxGrading (M.shift a) N d
        rw [boxGrading_shift_left]
        exact hx }

/-- **`M ⊠ N{b} ≅ (M ⊠ N){b}`**, the identity on `M ⊗[k] N`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
eq. (2.41), pdf p. 25, and §3.1, pdf p. 35 (Proposition 3.1: `ℤ[q,q⁻¹]`-algebras).

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
def boxProdShiftRightIso (b : ℤ) : M.boxProd (N.shift b) ≅ (M.boxProd N).shift b where
  hom :=
    { hom := { toFun := fun x => x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      map_mem := fun d x hx => by
        show x ∈ boxGrading M N (d - b)
        rw [← boxGrading_shift_right]
        exact hx }
  inv :=
    { hom := { toFun := fun x => x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      map_mem := fun d x hx => by
        show x ∈ boxGrading M (N.shift b) d
        rw [boxGrading_shift_right]
        exact hx }

end Shift

end GradedKlrModule

namespace KlrParabolicInclusion

variable {μ : I →₀ ℕ} {h : ν + ν' = μ} (ι : G.KlrParabolicInclusion k ν ν' μ h)
variable (N : G.GradedKlrPairModule.{v} k ν ν')

attribute [local instance] indModuleK

/-- The pinned grading of `Ind(N{a})` is that of `Ind N` moved up by `a`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
eq. (2.41), pdf p. 25, and §3.1, pdf p. 35 (Proposition 3.1: `ℤ[q,q⁻¹]`-algebras).

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem indGrading_shift (a d : ℤ) : ι.indGrading (N.shift a) d = ι.indGrading N (d - a) := by
  unfold indGrading
  congr 1
  ext y
  constructor
  · rintro ⟨e, f, b, n, hef, hb, hn, rfl⟩
    exact ⟨e, f - a, b, n, by omega, hb, hn, rfl⟩
  · rintro ⟨e, f, b, n, hef, hb, hn, rfl⟩
    exact ⟨e, f + a, b, n, by omega, hb, show n ∈ N.grading (f + a - a) by simp [hn], rfl⟩

/-- **`Ind(N{a}) ≅ (Ind N){a}`**, the identity on carriers: graded `Ind` commutes with shifts.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
eq. (2.41), pdf p. 25, and §3.1, pdf p. 35 (Proposition 3.1: `ℤ[q,q⁻¹]`-algebras).

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
def gradedIndShiftIso (a : ℤ) : ι.gradedInd (N.shift a) ≅ (ι.gradedInd N).shift a where
  hom :=
    { hom := { toFun := fun x => x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      map_mem := fun d x hx => by
        show x ∈ ι.indGrading N (d - a)
        rw [← indGrading_shift]
        exact hx }
  inv :=
    { hom := { toFun := fun x => x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      map_mem := fun d x hx => by
        show x ∈ ι.indGrading (N.shift a) d
        rw [indGrading_shift]
        exact hx }

end KlrParabolicInclusion

end SimpleGraph

namespace SimpleGraph

universe u

variable {I : Type*} (G : SimpleGraph I)

section EmptyPMod

variable (k : Type u) [Field k]

attribute [local instance] klrEmptyModuleK

/-- The one-dimensional module over `R(∅)` as an object of `R(∅)-mod` (generated by `1`).
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
def klrEmptyMod : G.KlrMod.{u} k 0 :=
  ⟨G.klrEmptyModule k, by
    have : Module.Finite k (G.klrEmptyModule k).carrier := inferInstanceAs (Module.Finite k k)
    exact Module.Finite.of_restrictScalars_finite k _ _⟩

/-- The one-dimensional module over `R(∅)` is projective in `R(∅)-mod`: an epi `E → X` is onto
in degree `0` (else a functional on `X₀` vanishing on the image of `E₀` gives a nonzero `X → k`
killed by the epi), so `1 ↦ x` lifts.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
Proposition 3.3 (proof), pdf p. 36 (`1 = [P∅]`).

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem projective_klrEmptyMod : Projective (G.klrEmptyMod k) := by
  refine ⟨fun {E X} f e _ => ?_⟩
  have h10 : (1 : k) ∈ (G.klrEmptyModule k).grading 0 := by
    show (1 : k) ∈ (if (0 : ℤ) = 0 then ⊤ else ⊥ : Submodule k k)
    rw [if_pos rfl]; trivial
  have hx0 : f.hom.hom (1 : k) ∈ X.obj.grading 0 := f.hom.map_mem 0 (1 : k) h10
  obtain ⟨y, hy0, hyx⟩ : ∃ y ∈ E.obj.grading 0, e.hom.hom y = f.hom.hom (1 : k) := by
    by_contra hne
    simp only [not_exists, not_and] at hne
    let W : Submodule k (X.obj.grading 0) :=
      ((E.obj.grading 0).map (e.hom.hom.restrictScalars k)).comap (X.obj.grading 0).subtype
    have hxW : (⟨_, hx0⟩ : X.obj.grading 0) ∉ W := by
      rintro ⟨y, hy, hyx⟩
      exact hne y hy hyx
    obtain ⟨χ, hχx, hχW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hxW inferInstance
    let π : X.obj.carrier →ₗ[k] X.obj.grading 0 :=
      DirectSum.component k ℤ (fun d => X.obj.grading d) 0 ∘ₗ
        (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) X.obj.isInternal).symm.toLinearMap
    have hπ0 (m : X.obj.carrier) (hm : m ∈ X.obj.grading 0) : π m = ⟨m, hm⟩ :=
      X.obj.isInternal.ofBijective_coeLinearMap_same ⟨m, hm⟩
    have hπne (d : ℤ) (hd : d ≠ 0) (m : X.obj.carrier) (hm : m ∈ X.obj.grading d) : π m = 0 :=
      X.obj.isInternal.ofBijective_coeLinearMap_of_mem_ne hd hm
    let φ : X.obj.carrier →ₗ[G.KlrHull k (0 : I →₀ ℕ).degree] k :=
      { toFun := fun m => χ (π m)
        map_add' := fun m m' => by rw [map_add, map_add]
        map_smul' := fun a m => by
          show χ (π (a • m)) = G.klrEmptyAug k a * χ (π m)
          rw [GradedKlrModule.smul_eq_klrEmptyAug_smul, map_smul, map_smul, smul_eq_mul] }
    let g : X ⟶ G.klrEmptyMod k := ⟨⟨φ, fun d m hm => by
      show χ (π m) ∈ (if d = 0 then ⊤ else ⊥ : Submodule k k)
      by_cases hd : d = 0
      · rw [if_pos hd]; trivial
      · rw [if_neg hd, hπne d hd m hm, map_zero]; exact zero_mem _⟩⟩
    have hg : e ≫ g = e ≫ 0 := by
      refine InducedCategory.hom_ext
        (SimpleGraph.GradedKlrModule.Hom.ext (LinearMap.ext fun y => ?_))
      show χ (π (e.hom.hom y)) = 0
      have hy : y ∈ ⨆ d, E.obj.grading d := E.obj.isInternal.submodule_iSup_eq_top ▸ trivial
      refine Submodule.iSup_induction (fun d => E.obj.grading d)
        (motive := fun y => χ (π (e.hom.hom y)) = 0) hy (fun d y hy => ?_) ?_ fun y z hy hz => ?_
      · by_cases hd : d = 0
        · subst hd
          rw [hπ0 _ (e.hom.map_mem 0 y hy)]
          have hw : (⟨e.hom.hom y, e.hom.map_mem 0 y hy⟩ : X.obj.grading 0) ∈ W := ⟨y, hy, rfl⟩
          have := Submodule.mem_map_of_mem (f := χ) hw
          rw [hχW] at this
          exact (Submodule.mem_bot k).1 this
        · rw [hπne d hd _ (e.hom.map_mem d y hy), map_zero]
      · simp only [map_zero]
      · simp only [map_add, hy, hz, add_zero]
    have h0 : φ (f.hom.hom (1 : k)) = 0 :=
      congrArg (fun h : X ⟶ G.klrEmptyMod k => h.hom.hom (f.hom.hom (1 : k)))
        ((cancel_epi e).1 hg)
    exact hχx (by rw [← hπ0 _ hx0]; exact h0)
  let l : k →ₗ[G.KlrHull k (0 : I →₀ ℕ).degree] E.obj.carrier :=
    { toFun := fun c => c • y
      map_add' := fun c c' => add_smul c c' y
      map_smul' := fun a c => by
        show (G.klrEmptyAug k a * c) • y = a • (c • y)
        rw [GradedKlrModule.smul_eq_klrEmptyAug_smul, mul_smul] }
  have hl (d : ℤ) (c : k) (hc : c ∈ (if d = 0 then ⊤ else ⊥ : Submodule k k)) :
      l c ∈ E.obj.grading d := by
    by_cases hd : d = 0
    · subst hd
      exact Submodule.smul_mem _ c hy0
    · rw [if_neg hd, Submodule.mem_bot] at hc
      rw [hc, map_zero l]
      exact zero_mem _
  have hle (c : k) : e.hom.hom (l c) = f.hom.hom c := by
    show e.hom.hom (c • y) = f.hom.hom c
    rw [LinearMap.map_smul_of_tower, hyx]
    exact (LinearMap.map_smul_of_tower f.hom.hom c (1 : k)).symm.trans
      (congrArg f.hom.hom (mul_one c))
  exact ⟨⟨⟨l, hl⟩⟩, InducedCategory.hom_ext
    (SimpleGraph.GradedKlrModule.Hom.ext (LinearMap.ext fun c => hle c))⟩

/-- `P_∅`, the one-dimensional module over `R(∅)`, as an object of `R(∅)-pmod`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
Proposition 3.3 (proof), pdf p. 36.
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
def klrEmptyPMod : G.KlrPMod.{u} k 0 := ⟨G.klrEmptyMod k, G.projective_klrEmptyMod k⟩

/-- **The unit element `1 = [P_∅]` of `K₀(R)`**, in the summand `K₀(R(0))`. That it is a unit
for the product `[Ind]` is NOT claimed here: the product is not declared here.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
Proposition 3.3 (proof), where the unit is `1 = [P_∅]`.
Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
def klrK0One [DecidableEq I] : G.KlrK0Sum.{u} k :=
  DirectSum.of (fun ν => G.KlrK0.{u} k ν) 0 (QuotientAddGroup.mk (.of (G.klrEmptyPMod k)))

end EmptyPMod

end SimpleGraph
