/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Algebra/Category/ModuleCat/Basic.lean
  Copyright (c) 2019 Robert A. Spencer. Authors: Robert A. Spencer, Markus Himmel
-/
import Canon.RepresentationTheory.Categorification.KLR.BoxProd.Map
import Canon.RepresentationTheory.Categorification.KLR.GlobalGradedResInd.Finite

noncomputable section

open CategoryTheory TensorProduct QuiverHecke

universe uI uk v

namespace SimpleGraph

variable {I : Type*} {G : SimpleGraph I} {k : Type*} [CommRing k] {ν ν' : I →₀ ℕ}

namespace GradedKlrModule

/-- The maps `M ⟶ N` of graded `R(ν)`-modules form an abelian group, under pointwise addition;
its zero is the zero map.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
p. 25 (graded modules and grading-preserving maps), and §3.1, pdf p. 35 (maps on Grothendieck
groups).

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
instance homAddCommGroup (M N : G.GradedKlrModule.{v} k ν) : AddCommGroup (M ⟶ N) :=
  letI : Add (M ⟶ N) := ⟨fun f g =>
    ⟨f.hom + g.hom, fun d x hx => add_mem (f.map_mem d x hx) (g.map_mem d x hx)⟩⟩
  letI : Neg (M ⟶ N) := ⟨fun f => ⟨-f.hom, fun d x hx => neg_mem (f.map_mem d x hx)⟩⟩
  letI : Sub (M ⟶ N) := ⟨fun f g =>
    ⟨f.hom - g.hom, fun d x hx => sub_mem (f.map_mem d x hx) (g.map_mem d x hx)⟩⟩
  letI : SMul ℕ (M ⟶ N) := ⟨fun n f => ⟨n • f.hom, fun d x hx => nsmul_mem (f.map_mem d x hx) n⟩⟩
  letI : SMul ℤ (M ⟶ N) := ⟨fun n f => ⟨n • f.hom, fun d x hx => zsmul_mem (f.map_mem d x hx) n⟩⟩
  Function.Injective.addCommGroup (fun f : M ⟶ N => f.hom) (fun _ _ h => Hom.ext h) rfl
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

variable {M N P : G.GradedKlrModule.{v} k ν}

/-- The underlying map of a sum is the sum of the underlying maps.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
@[simp] theorem add_hom (f g : M ⟶ N) : (f + g).hom = f.hom + g.hom := rfl

/-- The underlying map of `-f` is `-f`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
@[simp] theorem neg_hom (f : M ⟶ N) : (-f).hom = -f.hom := rfl

/-- The underlying map of `f - g` is `f - g`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
@[simp] theorem sub_hom (f g : M ⟶ N) : (f - g).hom = f.hom - g.hom := rfl

/-- The underlying map of the zero morphism is the zero map.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
@[simp] theorem zero_hom' : (0 : M ⟶ N).hom = 0 := rfl

/-- **Graded `R(ν)`-modules form a preadditive category**: composition is biadditive. Hence
`R(ν)-mod` and `R(ν)-pmod` (full subcategories) are preadditive too.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
p. 25, and §3.1, pdf p. 35.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
instance preadditive : Preadditive (G.GradedKlrModule.{v} k ν) where
  add_comp _ _ _ f f' g := Hom.ext (LinearMap.comp_add f.hom f'.hom g.hom)
  comp_add _ _ _ f g g' := Hom.ext (LinearMap.add_comp f.hom g'.hom g.hom)

end GradedKlrModule

namespace GradedKlrPairModule

/-- The maps `M ⟶ N` of graded `R(ν) ⊗ R(ν′)`-modules form an abelian group, under pointwise
addition; its zero is the zero map.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35 (`R(ν) ⊗ R(ν′)-mod`; maps on Grothendieck groups).

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
instance homAddCommGroup (M N : G.GradedKlrPairModule.{v} k ν ν') : AddCommGroup (M ⟶ N) :=
  letI : Add (M ⟶ N) := ⟨fun f g =>
    ⟨f.hom + g.hom, fun d x hx => add_mem (f.map_mem d x hx) (g.map_mem d x hx)⟩⟩
  letI : Neg (M ⟶ N) := ⟨fun f => ⟨-f.hom, fun d x hx => neg_mem (f.map_mem d x hx)⟩⟩
  letI : Sub (M ⟶ N) := ⟨fun f g =>
    ⟨f.hom - g.hom, fun d x hx => sub_mem (f.map_mem d x hx) (g.map_mem d x hx)⟩⟩
  letI : SMul ℕ (M ⟶ N) := ⟨fun n f => ⟨n • f.hom, fun d x hx => nsmul_mem (f.map_mem d x hx) n⟩⟩
  letI : SMul ℤ (M ⟶ N) := ⟨fun n f => ⟨n • f.hom, fun d x hx => zsmul_mem (f.map_mem d x hx) n⟩⟩
  Function.Injective.addCommGroup (fun f : M ⟶ N => f.hom) (fun _ _ h => Hom.ext h) rfl
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

variable {M N : G.GradedKlrPairModule.{v} k ν ν'}

/-- The underlying map of a sum is the sum of the underlying maps (pair modules).
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
@[simp] theorem add_hom (f g : M ⟶ N) : (f + g).hom = f.hom + g.hom := rfl

/-- The underlying map of `-f` is `-f` (pair modules).
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
@[simp] theorem neg_hom (f : M ⟶ N) : (-f).hom = -f.hom := rfl

/-- The underlying map of the zero morphism is the zero map (pair modules).
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
@[simp] theorem zero_hom' : (0 : M ⟶ N).hom = 0 := rfl

/-- **Graded `R(ν) ⊗ R(ν′)`-modules form a preadditive category**: composition is biadditive.
Hence `R(ν) ⊗ R(ν′)-mod` and `-pmod` (full subcategories) are preadditive too.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
instance preadditive : Preadditive (G.GradedKlrPairModule.{v} k ν ν') where
  add_comp _ _ _ f f' g := Hom.ext (LinearMap.comp_add f.hom f'.hom g.hom)
  comp_add _ _ _ f g g' := Hom.ext (LinearMap.add_comp f.hom g'.hom g.hom)

end GradedKlrPairModule

namespace GradedKlrModule

variable {M M' : G.GradedKlrModule.{v} k ν} {N N' : G.GradedKlrModule.{v} k ν'}

/-- **`⊠` is additive in the first variable**: `(f₁ + f₂) ⊠ g = f₁ ⊠ g + f₂ ⊠ g`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf pp. 35–36 (`[Ind](x₁, x₂)`, maps on Grothendieck groups).

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem add_boxProdMap (f₁ f₂ : M ⟶ M') (g : N ⟶ N') :
    boxProdMap (f₁ + f₂) g = boxProdMap f₁ g + boxProdMap f₂ g :=
  GradedKlrPairModule.Hom.ext (boxProdMap_add_left (f₁ + f₂) f₁ f₂ rfl g)

/-- **`⊠` is additive in the second variable**: `f ⊠ (g₁ + g₂) = f ⊠ g₁ + f ⊠ g₂`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf pp. 35–36 (`[Ind](x₁, x₂)`, maps on Grothendieck groups).

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem boxProdMap_add (f : M ⟶ M') (g₁ g₂ : N ⟶ N') :
    boxProdMap f (g₁ + g₂) = boxProdMap f g₁ + boxProdMap f g₂ :=
  GradedKlrPairModule.Hom.ext (boxProdMap_add_right f (g₁ + g₂) g₁ g₂ rfl)

/-- The functor `M ↦ M ⊠ N` (for a fixed `N`) is additive.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf pp. 35–36.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
instance boxProdLeft_additive (N : G.GradedKlrModule.{v} k ν') :
    (Prod.sectL (G.GradedKlrModule.{v} k ν) N ⋙ boxProdFunctor G k ν ν').Additive where
  map_add {_ _ f₁ f₂} := by
    show boxProdMap (f₁ + f₂) (𝟙 N) = boxProdMap f₁ (𝟙 N) + boxProdMap f₂ (𝟙 N)
    exact add_boxProdMap f₁ f₂ (𝟙 N)

/-- The functor `N ↦ M ⊠ N` (for a fixed `M`) is additive.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf pp. 35–36.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
instance boxProdRight_additive (M : G.GradedKlrModule.{v} k ν) :
    (Prod.sectR M (G.GradedKlrModule.{v} k ν') ⋙ boxProdFunctor G k ν ν').Additive where
  map_add {_ _ g₁ g₂} := by
    show boxProdMap (𝟙 M) (g₁ + g₂) = boxProdMap (𝟙 M) g₁ + boxProdMap (𝟙 M) g₂
    exact boxProdMap_add (𝟙 M) g₁ g₂

end GradedKlrModule

/-- Forgetting the grading of pair modules is additive.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
p. 25, and §3.1, pdf p. 35.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
instance forgetPair_additive :
    (forgetPair G k ν ν' : G.GradedKlrPairModule.{v} k ν ν' ⥤ _).Additive where
  map_add := rfl

end SimpleGraph

namespace ModuleCat

universe u

variable {A B : Type u} [Ring A] [Ring B] (ι : B →ₙ+* A)

/-- The library's (ungraded) induction `M ↦ A ⊗_B M` along a non-unital ring map is additive:
`[a ⊗ (f + g) m] = [a ⊗ f m] + [a ⊗ g m]`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6
(induction), and §3.1, pdf p. 35.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
instance nonUnitalInduce_additive : (nonUnitalInduce.{u, v} ι).Additive where
  map_add {_ _ f g} := ModuleCat.hom_ext <| Submodule.linearMap_qext _ <|
    AlgebraTensorModule.ext fun a m =>
      congrArg (Submodule.Quotient.mk (p := ι.inducedRelations _)) (tmul_add a (f.hom m) (g.hom m))

end ModuleCat

namespace SimpleGraph

variable {I : Type uI} {G : SimpleGraph I} {k : Type uk} [CommRing k]

namespace GradedKlrModule

variable {ν : I →₀ ℕ}

/-- An element of `R(ν)` of degree `e` raises degrees by `e`: `R(ν)_e M_f ⊆ M_{f+e}`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
p. 25 (graded modules).

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem smul_mem_of_mem_klrGradedPart (M : G.GradedKlrModule.{v} k ν) {e f : ℤ}
    {a : G.KlrHull k ν.degree} (ha : a ∈ G.klrGradedPart k ν.degree e) {x : M.carrier}
    (hx : x ∈ M.grading f) : a • x ∈ M.grading (f + e) := by
  induction ha using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, hl, rfl⟩ := hy
    rw [← hl]
    clear hl
    induction l with
    | nil => simpa using hx
    | cons g l ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, mul_smul]
      have := M.gen_smul_mem g _ _ ih
      rwa [show f + (l.map G.klrDegree).sum + G.klrDegree g =
        f + (G.klrDegree g + (l.map G.klrDegree).sum) by ring] at this
  | zero => rw [zero_smul]; exact zero_mem _
  | add y z _ _ hy hz => rw [add_smul]; exact add_mem hy hz
  | smul c y _ hy => rw [smul_assoc]; exact Submodule.smul_mem _ c hy

/-- The degree-`d` component: a `k`-linear map `M → M` that is the identity on `M_d` and zero on
every `M_j`, `j ≠ d`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
p. 25.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem exists_component (M : G.GradedKlrModule.{v} k ν) (d : ℤ) :
    ∃ c : M.carrier →ₗ[k] M.carrier, (∀ x ∈ M.grading d, c x = x) ∧
      (∀ j ≠ d, ∀ x ∈ M.grading j, c x = 0) := by
  let := M.isInternal.chooseDecomposition
  exact ⟨(M.grading d).subtype ∘ₗ DirectSum.component k ℤ (fun d => M.grading d) d ∘ₗ
    (DirectSum.decomposeLinearEquiv M.grading).toLinearMap,
    fun x hx => DirectSum.decompose_of_mem_same M.grading hx,
    fun j hj x hx => DirectSum.decompose_of_mem_ne M.grading hx hj⟩

/-- The image of a grading-preserving map is a graded submodule: if `y ∈ N_d`,
`z ∈ ⨆_{j ≠ d} N_j` and `z - y ∈ e(M)`, then `y ∈ e(M)`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
p. 25.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem mem_range_of_sub_mem {M N : G.GradedKlrModule.{v} k ν} (e : M ⟶ N) {d : ℤ}
    {y z : N.carrier} (hy : y ∈ N.grading d) (hz : z ∈ ⨆ (j : ℤ) (_ : j ≠ d), N.grading j)
    (hzy : z - y ∈ LinearMap.range e.hom) : y ∈ LinearMap.range e.hom := by
  obtain ⟨cN, hN1, hN2⟩ := exists_component N d
  obtain ⟨x, hx⟩ := hzy
  have hxM : x ∈ ⨆ j, M.grading j := by rw [M.isInternal.submodule_iSup_eq_top]; trivial
  obtain ⟨cM, hM1, hM2⟩ := exists_component M d
  have hcomm : ∀ x : M.carrier, x ∈ ⨆ j, M.grading j → e.hom (cM x) = cN (e.hom x) := by
    intro x hx
    refine Submodule.iSup_induction M.grading
      (motive := fun x => e.hom (cM x) = cN (e.hom x)) hx (fun j w hw => ?_)
      (by rw [map_zero, map_zero, map_zero]) (fun w w' hw hw' => ?_)
    · by_cases hj : j = d
      · subst hj
        rw [hM1 w hw, hN1 _ (e.map_mem _ _ hw)]
      · rw [hM2 j hj w hw, map_zero, hN2 j hj _ (e.map_mem _ _ hw)]
    · rw [map_add, map_add, hw, hw', map_add, map_add]
  have hz0 : cN z = 0 := by
    have hle : (⨆ (j : ℤ) (_ : j ≠ d), N.grading j) ≤ LinearMap.ker cN :=
      iSup₂_le fun j hj w hw => LinearMap.mem_ker.2 (hN2 j hj w hw)
    exact LinearMap.mem_ker.1 (hle hz)
  have h1 := congrArg cN hx
  change cN (e.hom x) = cN (z - y) at h1
  rw [← hcomm x hxM, map_sub, hz0, hN1 y hy, zero_sub] at h1
  refine neg_mem_iff.1 ?_
  rw [← h1]
  exact LinearMap.mem_range_self _ _

end GradedKlrModule

/-- An epimorphism of `R(ν)-mod` is onto: its graded cokernel `N / e(M)` (graded by the images of
the `N_d`), finitely generated, is zero.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
p. 25 (`R(ν)-mod`), and §3.1, pdf p. 35 (projectives).

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem KlrMod.surjective_of_epi {ν : I →₀ ℕ} {M N : G.KlrMod.{v} k ν} (e : M ⟶ N) [Epi e] :
    Function.Surjective e.hom.hom := by
  have := N.property
  let Qg : G.GradedKlrModule.{v} k ν :=
    { carrier := N.obj.carrier ⧸ LinearMap.range e.hom.hom
      grading := fun d =>
        (N.obj.grading d).map ((LinearMap.range e.hom.hom).mkQ.restrictScalars k)
      isInternal := by
        rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
        constructor
        · intro d
          rw [Submodule.disjoint_def]
          rintro _ ⟨y, hy, rfl⟩ hq
          simp_rw [← Submodule.map_iSup] at hq
          obtain ⟨z, hz, hzy⟩ := hq
          exact (Submodule.Quotient.mk_eq_zero _).2
            (GradedKlrModule.mem_range_of_sub_mem e.hom hy hz ((Submodule.Quotient.eq _).1 hzy))
        · rw [← Submodule.map_iSup, N.obj.isInternal.submodule_iSup_eq_top, Submodule.map_top,
            LinearMap.range_eq_top]
          intro q
          obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
          exact ⟨y, rfl⟩
      gen_smul_mem := fun g d q => by
        rintro ⟨y, hy, rfl⟩
        exact ⟨_, N.obj.gen_smul_mem g d y hy, rfl⟩
      klrUnit_smul := fun q => by
        induction q using Submodule.Quotient.induction_on with
        | H y => rw [← Submodule.Quotient.mk_smul, N.obj.klrUnit_smul] }
  let Q : G.KlrMod.{v} k ν := ⟨Qg, Module.Finite.quotient _ _⟩
  let π : N ⟶ Q := ObjectProperty.homMk ⟨(LinearMap.range e.hom.hom).mkQ, fun d y hy =>
    ⟨y, hy, rfl⟩⟩
  have h : e ≫ π = e ≫ 0 := ObjectProperty.hom_ext _ (GradedKlrModule.Hom.ext (LinearMap.ext
    fun x => (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩))
  intro y
  have := congrArg (fun g => g.hom.hom y) ((cancel_epi e).1 h)
  exact (Submodule.Quotient.mk_eq_zero _).1 this

/-- A map of `R(ν) ⊗ R(ν′)-mod` that is onto is an epimorphism.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem KlrPairMod.epi_of_surjective {ν ν' : I →₀ ℕ} {N N' : G.KlrPairMod.{v} k ν ν'}
    (e : N ⟶ N') (he : Function.Surjective e.hom.hom) : Epi e :=
  ⟨fun {_} g h hgh => ObjectProperty.hom_ext _ (GradedKlrPairModule.Hom.ext
    (LinearMap.ext fun y => by
      obtain ⟨x, rfl⟩ := he y
      exact congrArg (fun φ => φ.hom.hom x) hgh))⟩

namespace KlrParabolicInclusion

variable {ν ν' μ : I →₀ ℕ} {h : ν + ν' = μ} (ι : G.KlrParabolicInclusion k ν ν' μ h)

attribute [local instance] indModuleK NonUnitalRingHom.cornerSubgroupModule

/-- The class `[a ⊗ n]` of `a ⊗ n` in `Ind N = R(μ) ⊗_{R(ν)⊗R(ν′)} N`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6
(induction).

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
def indMk (N : G.GradedKlrPairModule.{v} k ν ν') (a : G.KlrHull k μ.degree) (n : N.carrier) :
    (ι.gradedInd N).carrier :=
  Submodule.Quotient.mk (p := NonUnitalRingHom.inducedRelations ι.ringHom N.carrier)
    (a ⊗ₜ[ℤ] n)

variable (N : G.GradedKlrPairModule.{v} k ν ν')

/-- `[a ⊗ (n + n')] = [a ⊗ n] + [a ⊗ n']`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem indMk_add (a : G.KlrHull k μ.degree) (n n' : N.carrier) :
    ι.indMk N a (n + n') = ι.indMk N a n + ι.indMk N a n' :=
  (congrArg (Submodule.Quotient.mk (p := NonUnitalRingHom.inducedRelations ι.ringHom N.carrier))
    (tmul_add a n n')).trans (Submodule.Quotient.mk_add _)

/-- `a' • [a ⊗ n] = [a' a ⊗ n]`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem smul_indMk (a' a : G.KlrHull k μ.degree) (n : N.carrier) :
    a' • ι.indMk N a n = ι.indMk N (a' * a) n := by
  change Submodule.Quotient.mk (p := NonUnitalRingHom.inducedRelations ι.ringHom N.carrier)
    (a' • (a ⊗ₜ[ℤ] n)) = _
  rw [smul_tmul', smul_eq_mul]
  rfl

/-- `[a ⊗ b n] = [a ι(b) ⊗ n]`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6.

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem indMk_smul (a : G.KlrHull k μ.degree) (b : G.KlrPairHull k ν ν') (n : N.carrier) :
    ι.indMk N a (b • n) = ι.indMk N (a * ι.toHom b) n :=
  ι.mk_tmul_smul N a b n

/-- `[1 ⊗ n] ∈ (Ind N)_d` for `n ∈ N_d`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6
(graded `Ind`, no shift).

Catalogue: qt-con-product-on-k0-r-by-graded-induction. -/
theorem indMk_one_mem {d : ℤ} {n : N.carrier} (hn : n ∈ N.grading d) :
    ι.indMk N 1 n ∈ ι.indGrading N d :=
  Submodule.subset_span ⟨0, d, 1, n, zero_add d, one_mem_klrGradedPart, hn, rfl⟩

variable {N} {M : G.GradedKlrModule.{max uI uk v} k μ}

end KlrParabolicInclusion

end SimpleGraph
