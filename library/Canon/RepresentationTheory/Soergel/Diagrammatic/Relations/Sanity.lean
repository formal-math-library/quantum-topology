import Canon.RepresentationTheory.Soergel.Diagrammatic.Relations
import Canon.RepresentationTheory.Soergel.Diagrammatic.Generators.Sanity
import Canon.RepresentationTheory.Soergel.Demazure.Sanity
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.End
import Canon.Models.SoergelDC1A2

universe u v w

open Module TensorProduct CategoryTheory MonoidalCategory MvPolynomial

namespace SoergelRelationsSanity

open CoxeterMatrix

noncomputable section

section Model

attribute [local instance] CategoryTheory.endofunctorMonoidalCategory

/-- The scalars `Q = ℚ × ℚ`: functions on the regular orbit `{(1, 0), (0, 1)}` of `S₂` on `ℚ²`. -/
abbrev Q : Type := ℚ × ℚ

/-- The simple reflection acting on `Q`: the swap. -/
def σ : Q →+* Q := (RingEquiv.prodComm : ℚ × ℚ ≃+* ℚ × ℚ).toRingHom

/-- The root `α = x₀ - x₁ = (1, -1)`, its own inverse. -/
def α : Q := (1, -1)

/-- `σ` is an involution. -/
theorem σ_σ (q : Q) : σ (σ q) = q := rfl

/-- `σ α = -α`. -/
theorem σ_α : σ α = -α := by
  ext <;> simp [σ, α]

/-- `α` is its own inverse. -/
theorem α_mul_α : α * α = 1 := by
  ext <;> simp [α]

/-- `σ` fixes `ℚ`. -/
theorem σ_rat (c : ℚ) : σ (algebraMap ℚ Q c) = algebraMap ℚ Q c := rfl

/-- `M ↦ M^σ`. -/
abbrev Tw : ModuleCat.{0} Q ⥤ ModuleCat.{0} Q := ModuleCat.restrictScalars σ

/-- `B_s : M ↦ M ⊕ M^σ`. -/
def Bf : ModuleCat.{0} Q ⥤ ModuleCat.{0} Q where
  obj M := ModuleCat.of Q (M × Tw.obj M)
  map f := ModuleCat.ofHom (f.hom.prodMap (Tw.map f).hom)
  map_id _ := rfl
  map_comp _ _ := rfl

variable {M : ModuleCat.{0} Q}

/-- `M^σ → M`, the identity of the underlying group. -/
def un (m : Tw.obj M) : M := m

/-- `M → M^σ`, the identity of the underlying group. -/
def tw (m : M) : Tw.obj M := m

/-- Elements of `M^σ` are equal when their underlying elements are. -/
theorem ext_tw (m m' : Tw.obj M) (h : un m = un m') : m = m' := h

/-- `q` acts on `M^σ` through `σ q`. -/
theorem un_smul (q : Q) (m : Tw.obj M) : un (q • m) = σ q • un m := rfl

variable (M)

/-- The start dot `m ↦ (α m, 0)`. -/
def dotS : M →ₗ[Q] Bf.obj M where
  toFun m := (α • m, 0)
  map_add' _ _ := Prod.ext (smul_add _ _ _) (add_zero _).symm
  map_smul' q m := Prod.ext (smul_comm α q m) (smul_zero _).symm

/-- The end dot `(a, c) ↦ a`. -/
def dotE : Bf.obj M →ₗ[Q] M := LinearMap.fst Q M (Tw.obj M)

/-- The merge `((a, c), (d, e)) ↦ (α⁻¹ (a - e), α⁻¹ (d - c))`, `α⁻¹ = α`. -/
def mergeL : Bf.obj (Bf.obj M) →ₗ[Q] Bf.obj M where
  toFun x := (α • (x.1.1 - un (un x.2).2), tw (α • ((un x.2).1 - un x.1.2)))
  map_add' x y := by
    refine Prod.ext ?_ (ext_tw _ _ ?_)
    · change α • ((x.1.1 + y.1.1) - (un (un x.2).2 + un (un y.2).2)) =
        α • (x.1.1 - un (un x.2).2) + α • (y.1.1 - un (un y.2).2)
      rw [← smul_add]; congr 1; abel
    · change α • (((un x.2).1 + (un y.2).1) - (un x.1.2 + un y.1.2)) =
        α • ((un x.2).1 - un x.1.2) + α • ((un y.2).1 - un y.1.2)
      rw [← smul_add]; congr 1; abel
  map_smul' q x := by
    refine Prod.ext ?_ (ext_tw _ _ ?_)
    · change α • (q • x.1.1 - σ (σ q) • un (un x.2).2) = q • (α • (x.1.1 - un (un x.2).2))
      rw [σ_σ, ← smul_sub, smul_comm]
    · change α • (σ q • (un x.2).1 - σ q • un x.1.2) = σ q • (α • ((un x.2).1 - un x.1.2))
      rw [← smul_sub, smul_comm]

/-- The split `(u, v) ↦ ((u, v), (v, u))`. -/
def splitL : Bf.obj M →ₗ[Q] Bf.obj (Bf.obj M) where
  toFun x := ((x.1, x.2), tw (un x.2, tw x.1))
  map_add' x y := rfl
  map_smul' q x := by
    refine Prod.ext rfl (ext_tw _ _ (Prod.ext rfl (ext_tw _ _ ?_)))
    change q • x.1 = σ (σ q) • x.1
    rw [σ_σ]

variable {M}

/-- The start dot `𝟙 → B_s`. -/
def startDotT : 𝟭 (ModuleCat.{0} Q) ⟶ Bf where
  app M := ModuleCat.ofHom (dotS M)
  naturality _ _ f := by
    ext x
    exact Prod.ext (map_smul f.hom α x).symm (map_zero f.hom).symm

/-- The end dot `B_s → 𝟙`. -/
def endDotT : Bf ⟶ 𝟭 (ModuleCat.{0} Q) where
  app M := ModuleCat.ofHom (dotE M)

/-- The merge `B_s B_s → B_s`. -/
def mergeT : Bf ⋙ Bf ⟶ Bf where
  app M := ModuleCat.ofHom (mergeL M)
  naturality _ _ f := by
    ext x
    refine Prod.ext ?_ (ext_tw _ _ ?_)
    · change α • (f.hom x.1.1 - f.hom (un (un x.2).2)) = f.hom (α • (x.1.1 - un (un x.2).2))
      rw [map_smul, map_sub]
    · change α • (f.hom (un x.2).1 - f.hom (un x.1.2)) = f.hom (α • ((un x.2).1 - un x.1.2))
      rw [map_smul, map_sub]

/-- The split `B_s → B_s B_s`. -/
def splitT : Bf ⟶ Bf ⋙ Bf where
  app M := ModuleCat.ofHom (splitL M)

/-- Multiplication by `q` on every `Q`-module. -/
def boxNat (q : Q) : 𝟭 (ModuleCat.{0} Q) ⟶ 𝟭 _ where
  app M := ModuleCat.ofHom (q • LinearMap.id)
  naturality _ _ f := by
    ext x
    exact (map_smul f.hom q x).symm

/-- The model category: endofunctors of `Q`-modules, `F ⊗ G = F ⋙ G`. -/
abbrev CQ : Type 1 := ModuleCat.{0} Q ⥤ ModuleCat.{0} Q

/-- Endomorphisms of `𝟙` are equal when they agree pointwise. -/
theorem end_ext {φ ψ : End (𝟙_ CQ)}
    (h : ∀ M x, ((φ : 𝟙_ CQ ⟶ 𝟙_ CQ).app M).hom x = ((ψ : 𝟙_ CQ ⟶ 𝟙_ CQ).app M).hom x) :
    φ = ψ :=
  NatTrans.ext (funext fun M ↦ ModuleCat.hom_ext (LinearMap.ext (h M)))

/-- `Q`-boxes: `q ↦ (q · -)`. -/
def boxQ : Q →ₐ[ℚ] End (𝟙_ CQ) where
  toFun q := boxNat q
  map_one' := end_ext fun _ _ ↦ one_smul _ _
  map_mul' q q' := end_ext fun _ x ↦ mul_smul q q' x
  map_zero' := end_ext fun _ _ ↦ zero_smul _ _
  map_add' q q' := end_ext fun _ x ↦ add_smul q q' x
  commutes' _ := end_ext fun _ _ ↦ rfl

/-- Elias–Khovanov's realization of `A₁` (`DC_1`, `n = 1`) on `𝔥 = ℚ²`: `α^∨ = e₀ - e₁`,
`α = x₀ - x₁`. -/
def dc1A1 : (CoxeterMatrix.A 1).Realization ℚ (Fin 2 → ℚ) where
  coroot i := Pi.single i.castSucc 1 - Pi.single i.succ 1
  root i := LinearMap.proj (R := ℚ) (φ := fun _ ↦ ℚ) i.castSucc -
    LinearMap.proj (R := ℚ) (φ := fun _ ↦ ℚ) i.succ
  root_coroot i := by
    fin_cases i
    norm_num
  isLiftable i i' := by
    rw [Subsingleton.elim i' i, (CoxeterMatrix.A 1).diagonal i, pow_one]
    refine LinearMap.ext fun v ↦ involutive_preReflection ?_ v
    fin_cases i
    norm_num
  twoColorQuantum_eq_zero s t hst := (hst (Subsingleton.elim s t)).elim

/-- Evaluation at the regular orbit: `x₀ ↦ (1, 0)`, `x₁ ↦ (0, 1)`. -/
def evQ : Dual ℚ (Fin 2 → ℚ) →ₗ[ℚ] Q :=
  (LinearMap.applyₗ (Pi.single 0 1)).prod (LinearMap.applyₗ (Pi.single 1 1))

/-- `R = ℚ[x₀, x₁] → Q`. -/
def jQ : SymmetricAlgebra ℚ (Dual ℚ (Fin 2 → ℚ)) →ₐ[ℚ] Q := SymmetricAlgebra.lift evQ

/-- The Bott–Samelson generators of `DC_1` (`n = 1`) at the regular orbit `{(1, 0), (0, 1)}`. -/
def gensA1 : dc1A1.SoergelGenerators CQ where
  obj _ := Bf
  box := boxQ.comp jQ
  startDot _ := startDotT
  endDot _ := endDotT
  merge _ := mergeT
  split _ := splitT
  vertex s t h _ := (h (Subsingleton.elim s t)).elim

/-- The coordinate `x_j` of `𝔥 = ℚ²`. -/
abbrev xc (j : Fin 2) : SymmetricAlgebra ℚ (Dual ℚ (Fin 2 → ℚ)) :=
  SymmetricAlgebra.ι ℚ _ (LinearMap.proj (R := ℚ) (φ := fun _ ↦ ℚ) j)

/-- `x₀ ↦ (1, 0)`. -/
theorem jQ_x0 : jQ (xc 0) = (1, 0) := by
  simp [jQ, evQ]

/-- `x₁ ↦ (0, 1)`. -/
theorem jQ_x1 : jQ (xc 1) = (0, 1) := by
  simp [jQ, evQ]

/-- A box acts by multiplication. -/
theorem box_app (f : SymmetricAlgebra ℚ (Dual ℚ (Fin 2 → ℚ))) (M : ModuleCat.{0} Q) (m : M) :
    (((gensA1.box f : 𝟙_ CQ ⟶ 𝟙_ CQ)).app M).hom m = jQ f • m := rfl

/-- Unlike the unit model, the model satisfies the needle relation (3.18). -/
theorem needleRelation_gensA1 : gensA1.NeedleRelation 0 := by
  ext M x
  refine Prod.ext ?_ (ext_tw _ _ ?_)
  · change α • (x.1 - x.1) = 0
    rw [sub_self, smul_zero]
  · change α • (un x.2 - un x.2) = 0
    rw [sub_self, smul_zero]

/-- `dc1A1` is a realization of `DC_1`: `α^∨ = e₀ - e₁`, `α = x₀ - x₁`. -/
theorem dc1A1_hP : ∀ i, dc1A1.coroot i = Pi.single i.castSucc 1 - Pi.single i.succ 1 ∧
    dc1A1.root i = LinearMap.proj (R := ℚ) (φ := fun _ ↦ ℚ) i.castSucc -
      LinearMap.proj (R := ℚ) (φ := fun _ ↦ ℚ) i.succ :=
  fun _ ↦ ⟨rfl, rfl⟩

/-- The needle example in the Bott–Samelson model `gensA1`: the needle relation (3.18) holds, but
the needle with `x_0` in the eye is not zero (it is `∂_s(x_0) · id = id`). -/
theorem needle_test_gensA1 : gensA1.NeedleRelation 0 ∧
    gensA1.split 0 ≫ gensA1.obj 0 ◁ gensA1.polyLeft (xc 0) (gensA1.obj 0) ≫
      gensA1.merge 0 ≠ 0 := by
  refine ⟨needleRelation_gensA1, fun h ↦ ?_⟩
  have := congrArg (fun φ : Bf ⟶ Bf ↦ ((φ.app (ModuleCat.of Q Q)).hom
    (by exact (((1 : Q), (0 : Q)) : Q × Q) : Bf.obj (ModuleCat.of Q Q))).1) h
  change α • ((jQ (xc 0)) • (1 : Q) - σ (jQ (xc 0)) • (1 : Q)) = (0 : Q) at this
  rw [jQ_x0] at this
  simp [α, σ] at this

end Model

end

end SoergelRelationsSanity

namespace CoxeterMatrix.Realization

section Models

variable {B : Type u} {M : CoxeterMatrix B} {k : Type v} [CommRing k] {h : Type w}
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h)
  (x : h)

/-- The unit model satisfies all the Frobenius relations (3.1)–(3.9). -/
theorem SoergelGenerators.unitModel_frobeniusRelations (s : B) :
    (SoergelGenerators.unitModel P x).FrobeniusRelations s := by
  constructor <;>
    simp only [SoergelGenerators.unitModel, SoergelGenerators.cup, SoergelGenerators.cap,
      Category.id_comp, Category.comp_id] <;> monoidal

end Models

/-- In the unit model of `A₁` over `ℚ`, `1 ≠ 0` on `𝟙`: an identity is not zero. -/
private theorem id_unit_ne_zero : (𝟙 (𝟙_ (ModuleCat.{0} ℚ))) ≠ 0 := by
  intro h
  have := congrArg (fun φ : 𝟙_ (ModuleCat.{0} ℚ) ⟶ 𝟙_ _ ↦ (φ.hom (by exact (1 : ℚ)) : ℚ)) h
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply] at this
  exact (one_ne_zero : (1 : ℚ) ≠ 0) this

/-- A model with start dot `2` (and end dot `1`) fails the Frobenius relations (the unit law). -/
theorem SoergelGenerators.not_frobeniusRelations_scaledModel :
    ¬ (SoergelGenerators.scaledModel (Sanity.a1 ℚ) (1 : ℚ) (fun _ ↦ 2) (fun _ ↦ 1)
      (fun _ _ ↦ 1)).FrobeniusRelations 0 := by
  intro hF
  have h := hF.unit
  simp [SoergelGenerators.scaledModel, SoergelGenerators.unitModel] at h
  have := congrArg (fun φ : 𝟙_ (ModuleCat.{0} ℚ) ⟶ 𝟙_ _ ↦ φ.hom (by exact (1 : ℚ))) h
  norm_num at this

/-- The unit model fails the needle relation: its needle is `λ⁻¹ ≫ λ = 𝟙 ≠ 0`. -/
theorem SoergelGenerators.not_needleRelation_unitModel :
    ¬ (SoergelGenerators.unitModel (Sanity.a1 ℚ) (1 : ℚ)).NeedleRelation 0 := by
  intro h
  apply id_unit_ne_zero
  simp only [SoergelGenerators.NeedleRelation, SoergelGenerators.unitModel,
    Iso.inv_hom_id] at h
  exact h

/-- The unit model with the merge replaced by `0`. -/
noncomputable def SoergelGenerators.zeroMergeModel :
    (Sanity.a1 ℚ).SoergelGenerators (ModuleCat.{0} ℚ) :=
  { SoergelGenerators.unitModel (Sanity.a1 ℚ) (1 : ℚ) with merge := fun _ ↦ 0 }

/-- A model with zero merge satisfies the needle relation. -/
theorem SoergelGenerators.needleRelation_zeroMergeModel :
    SoergelGenerators.zeroMergeModel.NeedleRelation 0 :=
  Limits.comp_zero

section Fusing

variable {B : Type u} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] {P : M.Realization k h}
  {W : Type*} [Group W] {cs : CoxeterSystem M W}

/-- Under polynomial forcing, for `δ` with `∂_s δ = 1` (`α_s = δ - s(δ)`), the broken edge
`endDot ≫ startDot` is the fused edge `δ · id - id · s(δ)`. -/
theorem DiagrammaticHeckeModel.endDot_startDot_eq_fusedDots
    (D : P.DiagrammaticHeckeModel cs) (s : B) (δ : SymmetricAlgebra k (Dual k h))
    (hδ : SymmetricAlgebra.ι k _ (P.root s) = δ - P.polyAction cs (cs.simple s) δ) :
    D.gens.endDot s ≫ D.gens.startDot s = D.gens.fusedDots cs s δ := by
  have hf := D.forcing s δ 1 (by rw [mul_one]; exact hδ)
  rw [map_one] at hf
  simp only [SoergelGenerators.fusedDots, SoergelGenerators.polyLeft,
    SoergelGenerators.polyRight, hf, End.one_def, Category.id_comp, add_sub_cancel_left]

/-- Fusing with the constant `1` gives `0` (`1 · id - id · s(1)`). -/
theorem SoergelGenerators.fusedDots_one {C : Type*} [Category C] [MonoidalCategory C]
    [Preadditive C] [Linear k C] (G : P.SoergelGenerators C) (s : B) :
    G.fusedDots cs s 1 = 0 := by
  simp [SoergelGenerators.fusedDots, SoergelGenerators.polyLeft, SoergelGenerators.polyRight,
    End.one_def]

end Fusing

section DotRelations

open SoergelRelationsSanity in
/-- The unit model of `DC_1` (`n = 1`, the standard realization `dc1A1`) at `v = (1, 0)`
satisfies the dot relations: the broken line is `x_0(v) - x_1(v) = 1` and the barbell is
`x_0(v) - x_1(v) = 1`. -/
theorem SoergelGenerators.dotRelations_unitModel :
    (SoergelGenerators.unitModel dc1A1 ![1, 0]).DotRelations dc1A1_hP 0 := by
  constructor
  · change 𝟙 _ ≫ 𝟙 _ = (SoergelGenerators.unitModel dc1A1 ![1, 0]).polyLeft _ (𝟙_ _) -
      (SoergelGenerators.unitModel dc1A1 ![1, 0]).polyRight _ (𝟙_ _)
    rw [SoergelGenerators.unitModel_polyLeft, SoergelGenerators.unitModel_polyRight]
    simp
  · simp [SoergelGenerators.boxGenerator, SoergelGenerators.unitModel]

open SoergelRelationsSanity in
/-- The unit model at `v = (2, 0)` fails the dot relations (its barbell is `1 ≠ 2`). -/
theorem SoergelGenerators.not_dotRelations_unitModel :
    ¬ (SoergelGenerators.unitModel dc1A1 ![2, 0]).DotRelations dc1A1_hP 0 := by
  intro hD
  have h := hD.barbell
  simp [SoergelGenerators.boxGenerator, SoergelGenerators.unitModel] at h
  have := congrArg (fun φ : 𝟙_ (ModuleCat.{0} ℚ) ⟶ 𝟙_ _ ↦ (φ.hom (by exact (1 : ℚ)) : ℚ)) h
  simp only [Algebra.algebraMap_eq_smul_one] at this
  change (1 : ℚ) = 2 • (1 : ℚ) at this
  norm_num at this

end DotRelations

section Slides

attribute [local instance] endofunctorMonoidalCategory

variable {n : ℕ} (P : (CoxeterMatrix.A n).Realization (ℚ × ℚ) (Fin (n + 1) → ℚ × ℚ))
  (v : Fin (n + 1) → ℚ × ℚ)

/-- The swap of `ℚ × ℚ`. -/
noncomputable abbrev swapHom : ℚ × ℚ →+* ℚ × ℚ := (RingEquiv.prodComm : ℚ × ℚ ≃+* ℚ × ℚ)

/-- The endofunctor model with every `B_i` the restriction of scalars along the swap. -/
noncomputable def SoergelGenerators.swapModel :
    P.SoergelGenerators (ModuleCat.{0} (ℚ × ℚ) ⥤ ModuleCat.{0} (ℚ × ℚ)) :=
  { obj := fun _ ↦ ModuleCat.restrictScalars.{0} swapHom
    box := (SoergelGenerators.endModel P v).box
    startDot := fun _ ↦ 0
    endDot := fun _ ↦ 0
    merge := fun _ ↦ 0
    split := fun _ ↦ 0
    vertex := fun _ _ _ _ ↦ 0 }

private theorem swapModel_polyLeft
    (f : SymmetricAlgebra (ℚ × ℚ) (Dual (ℚ × ℚ) (Fin (n + 1) → ℚ × ℚ)))
    (i : Fin n) (N : ModuleCat.{0} (ℚ × ℚ)) (m : N) :
    ((((SoergelGenerators.swapModel P v).polyLeft f
      ((SoergelGenerators.swapModel P v).obj i)).app N).hom (by exact m) : N) =
      ((SymmetricAlgebra.lift (Module.Dual.eval _ _ v) f) • m : N) := rfl

private theorem swapModel_polyRight
    (f : SymmetricAlgebra (ℚ × ℚ) (Dual (ℚ × ℚ) (Fin (n + 1) → ℚ × ℚ)))
    (i : Fin n) (N : ModuleCat.{0} (ℚ × ℚ)) (m : N) :
    ((((SoergelGenerators.swapModel P v).polyRight f
      ((SoergelGenerators.swapModel P v).obj i)).app N).hom (by exact m) : N) =
      ((swapHom (SymmetricAlgebra.lift (Module.Dual.eval _ _ v) f)) • m : N) := rfl

variable (P₁ : (CoxeterMatrix.A 1).Realization (ℚ × ℚ) (Fin 2 → ℚ × ℚ))
  (hP₁ : ∀ i, P₁.coroot i = Pi.single i.castSucc 1 - Pi.single i.succ 1 ∧
    P₁.root i = LinearMap.proj (R := ℚ × ℚ) (φ := fun _ ↦ ℚ × ℚ) i.castSucc -
      LinearMap.proj (R := ℚ × ℚ) (φ := fun _ ↦ ℚ × ℚ) i.succ)
  (P₂ : (CoxeterMatrix.A 2).Realization (ℚ × ℚ) (Fin 3 → ℚ × ℚ))
  (hP₂ : ∀ i, P₂.coroot i = Pi.single i.castSucc 1 - Pi.single i.succ 1 ∧
    P₂.root i = LinearMap.proj (R := ℚ × ℚ) (φ := fun _ ↦ ℚ × ℚ) i.castSucc -
      LinearMap.proj (R := ℚ × ℚ) (φ := fun _ ↦ ℚ × ℚ) i.succ)

/-- At `v = ((1,0), (0,1))` the slide relations hold in the swap model: `x_0 + x_1 = (1,1)` and
`x_0 x_1 = 0` are swap-fixed (there is no far colour). `x_0 = (1,0)` alone is not. -/
theorem SoergelGenerators.polynomialSlideRelations_swapModel :
    (SoergelGenerators.swapModel P₁ ![(1, 0), (0, 1)]).PolynomialSlideRelations hP₁ 0 := by
  refine ⟨?_, ?_, fun j h0 h1 ↦ ?_⟩
  · ext N m
    refine (swapModel_polyLeft P₁ _ _ 0 N m).trans
      (Eq.trans ?_ (swapModel_polyRight P₁ _ _ 0 N m).symm)
    congr 1
    simp [swapHom]
  · ext N m
    refine (swapModel_polyLeft P₁ _ _ 0 N m).trans
      (Eq.trans ?_ (swapModel_polyRight P₁ _ _ 0 N m).symm)
    congr 1
    simp [swapHom]
  · fin_cases j <;> simp_all

/-- At `v = ((1,0), (1,0))` the slide of `x_0 + x_1 = (2,0)` fails: the swap sends it to `(0,2)`. -/
theorem SoergelGenerators.not_polynomialSlideRelations_swapModel :
    ¬ (SoergelGenerators.swapModel P₁ ![(1, 0), (1, 0)]).PolynomialSlideRelations hP₁ 0 := by
  intro hS
  have h := congrArg (fun φ ↦ ((φ.app (ModuleCat.of (ℚ × ℚ) (ℚ × ℚ))).hom
    (by exact ((1, 1) : ℚ × ℚ)) : ℚ × ℚ)) hS.slide_add
  simp only at h
  rw [swapModel_polyLeft P₁ _ _ 0 (ModuleCat.of (ℚ × ℚ) (ℚ × ℚ)) (1, 1),
    swapModel_polyRight P₁ _ _ 0 (ModuleCat.of (ℚ × ℚ) (ℚ × ℚ)) (1, 1)] at h
  simp [swapHom] at h

/-- For `n = 2` (colours `0, 1`, far coordinate `x_2` for the colour `0`), at
`v = ((1,0), (0,1), (1,1))` the slide relations of the colour `0` hold in the swap model:
`x_0 + x_1`, `x_0 x_1` and the far `x_2 = (1,1)` are swap-fixed. -/
theorem SoergelGenerators.polynomialSlideRelations_swapModel_far :
    (SoergelGenerators.swapModel P₂ ![(1, 0), (0, 1), (1, 1)]).PolynomialSlideRelations hP₂ 0 := by
  refine ⟨?_, ?_, fun j h0 h1 ↦ ?_⟩
  · ext N m
    refine (swapModel_polyLeft P₂ _ _ 0 N m).trans
      (Eq.trans ?_ (swapModel_polyRight P₂ _ _ 0 N m).symm)
    congr 1
    simp [swapHom]
  · ext N m
    refine (swapModel_polyLeft P₂ _ _ 0 N m).trans
      (Eq.trans ?_ (swapModel_polyRight P₂ _ _ 0 N m).symm)
    congr 1
    simp [swapHom]
  · have hj : j = 2 := by fin_cases j <;> simp_all
    subst hj
    ext N m
    refine (swapModel_polyLeft P₂ _ _ 0 N m).trans
      (Eq.trans ?_ (swapModel_polyRight P₂ _ _ 0 N m).symm)
    congr 1
    simp [swapHom]

/-- For `n = 2` at `v = ((1,0), (0,1), (1,0))` the slides of `x_0 + x_1 = (1,1)` and
`x_0 x_1 = 0` across the colour `0` still hold, but the far slide (3.13) of `x_2 = (1,0)` fails
(the swap sends it to `(0,1)`), so the slide relations fail. -/
theorem SoergelGenerators.not_polynomialSlideRelations_swapModel_far :
    ¬ (SoergelGenerators.swapModel P₂ ![(1, 0), (0, 1), (1, 0)]).PolynomialSlideRelations
      hP₂ 0 := by
  intro hS
  have h := congrArg (fun φ ↦ ((φ.app (ModuleCat.of (ℚ × ℚ) (ℚ × ℚ))).hom
    (by exact ((1, 1) : ℚ × ℚ)) : ℚ × ℚ)) (hS.slide_far 2 (by decide) (by decide))
  simp only at h
  rw [swapModel_polyLeft P₂ _ _ 0 (ModuleCat.of (ℚ × ℚ) (ℚ × ℚ)) (1, 1),
    swapModel_polyRight P₂ _ _ 0 (ModuleCat.of (ℚ × ℚ) (ℚ × ℚ)) (1, 1)] at h
  simp [swapHom] at h

end Slides

end CoxeterMatrix.Realization

namespace CoxeterMatrix

/-- The two sides of three-colour associativity (3.37) are different graphs: their second
levels are `a b c b a b` and `c a b c a b`, which differ since `a ≠ c` (`m_ac = 2`). -/
theorem threeColorLhs_levels_ne {B : Type u} {M : CoxeterMatrix B} {R : Type*} (a b c : B)
    (hab : M a b = 3) (hbc : M b c = 3) (hac : M a c = 2) :
    (threeColorLhs (R := R) a b c hab hbc hac).levels ≠
      (threeColorRhs (R := R) a b c hab hbc hac).levels := by
  intro h
  have := congrArg (·[1]?) h
  simp [threeColorLhs, threeColorRhs, CategoryTheory.StringDiagram.levels] at this
  obtain ⟨rfl, -⟩ := this
  rw [M.diagonal] at hac
  omega

variable {B : Type u} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] {P : M.Realization k h}
  {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear k C]

private theorem eval_ofEq (G : P.SoergelGenerators C) {a b a' b' : List B}
    (p : M.GraphPiece (SymmetricAlgebra k (Dual k h)) a b) (ha : a = a') (hb : b = b') :
    GraphPiece.eval G (p.ofEq ha hb) =
      eqToHom (by rw [ha]) ≫ GraphPiece.eval G p ≫ eqToHom (by rw [hb]) := by
  subst ha hb
  simp [GraphPiece.ofEq]

/-- Three-colour associativity (3.37) holds in any generating set whose `2m`-valent vertices are
all `0` (both sides have seven vertex layers). -/
theorem Realization.SoergelGenerators.threeColorAssociativity_of_vertex_eq_zero
    [MonoidalPreadditive C] (G : P.SoergelGenerators C)
    (hG : ∀ s t hst hm, G.vertex s t hst hm = 0) (a b c : B) (hab : M a b = 3)
    (hbc : M b c = 3) (hac : M a c = 2) : G.ThreeColorAssociativity a b c hab hbc hac := by
  simp only [Realization.SoergelGenerators.ThreeColorAssociativity, threeColorLhs,
    threeColorRhs, PlanarGraph.eval, CategoryTheory.StringDiagram.eval,
    CategoryTheory.StringDiagram.layerHom, GraphPiece.hexVertex, GraphPiece.crossVertex,
    eval_ofEq]
  simp [GraphPiece.eval, hG]

end CoxeterMatrix

namespace CoxeterMatrix

section ScaledThreeColor

variable {K : Type} [CommRing K]

private theorem modCat_comp_smul {X Y Z : ModuleCat.{0} K} (f : X ⟶ Y) (q : K) (g : Y ⟶ Z) :
    f ≫ (q • g) = q • (f ≫ g) := by
  ext; simp

private theorem modCat_smul_comp {X Y Z : ModuleCat.{0} K} (f : X ⟶ Y) (q : K) (g : Y ⟶ Z) :
    (q • f) ≫ g = q • (f ≫ g) := by
  ext; simp

private theorem modCat_conj_smul {X Y Z W : ModuleCat.{0} K} (f : X ⟶ Y) (q : K) (g : Y ⟶ Z)
    (e : Z ⟶ W) : f ≫ (q • g) ≫ e = q • (f ≫ g ≫ e) := by
  rw [modCat_smul_comp, modCat_comp_smul]

private theorem modCat_whiskerLeft_smul (X : ModuleCat.{0} K) {Y Z : ModuleCat.{0} K} (q : K)
    (f : Y ⟶ Z) : X ◁ (q • f) = q • (X ◁ f) :=
  MonoidalLinear.whiskerLeft_smul X q f

private theorem modCat_smul_whiskerRight {Y Z : ModuleCat.{0} K} (q : K) (f : Y ⟶ Z)
    (X : ModuleCat.{0} K) : (q • f) ▷ X = q • (f ▷ X) :=
  MonoidalLinear.smul_whiskerRight q f X

private theorem layerHom_smul {ι : Type*} (obj : ι → ModuleCat.{0} K) (l : List ι)
    {s t : List ι} (q : K)
    (g : StringDiagram.tensorWord obj s ⟶ StringDiagram.tensorWord obj t) (r : List ι) :
    StringDiagram.layerHom obj l (q • g) r = q • StringDiagram.layerHom obj l g r := by
  simp only [StringDiagram.layerHom, modCat_whiskerLeft_smul, modCat_smul_whiskerRight,
    modCat_comp_smul, modCat_smul_comp]

/-- A word of unit objects is isomorphic to the unit (left unitors). -/
private noncomputable def unitWordIso {B : Type u} : (w : List B) →
    StringDiagram.tensorWord (fun _ : B ↦ 𝟙_ (ModuleCat.{0} K)) w ≅ 𝟙_ (ModuleCat.{0} K)
  | [] => Iso.refl _
  | _ :: w => whiskerLeftIso (𝟙_ _) (unitWordIso w) ≪≫ λ_ _

variable {B : Type u} {M : CoxeterMatrix B} {h : Type w} [AddCommGroup h] [Module K h]
  [Module.Free K h] [Module.Finite K h] (P : M.Realization K h) (v₀ : h)

private theorem scaledModel_eval_vertex (c : B → B → K) (s t : B) (hst : s ≠ t)
    (hm : M s t ≠ 0) :
    GraphPiece.eval (Realization.SoergelGenerators.scaledModel P v₀ (fun _ ↦ 1) (fun _ ↦ 1) c)
        (GraphPiece.vertex (R := SymmetricAlgebra K (Dual K h)) s t hst hm) =
      c s t • GraphPiece.eval (Realization.SoergelGenerators.unitModel P v₀)
        (GraphPiece.vertex (R := SymmetricAlgebra K (Dual K h)) s t hst hm) := by
  simp only [GraphPiece.eval, Realization.SoergelGenerators.scaledModel, modCat_smul_comp,
    modCat_comp_smul]

private theorem scaledModel_obj (c : B → B → K) :
    (Realization.SoergelGenerators.scaledModel P v₀ (fun _ ↦ 1) (fun _ ↦ 1) c).obj =
      (Realization.SoergelGenerators.unitModel P v₀).obj := rfl

private theorem unitModel_eval_vertex (s t : B) (hst : s ≠ t) (hm : M s t ≠ 0) :
    GraphPiece.eval (Realization.SoergelGenerators.unitModel P v₀)
        (GraphPiece.vertex (R := SymmetricAlgebra K (Dual K h)) s t hst hm) =
      eqToHom (by
        simp only [Realization.SoergelGenerators.unitModel, CoxeterSystem.braidWord,
          List.map_const', CoxeterSystem.length_alternatingWord, M.symmetric,
          ← StringDiagram.foldr_map_tensor_eq_tensorWord]) := by
  simp only [GraphPiece.eval, Realization.SoergelGenerators.unitModel]
  erw [eqToHom_trans_assoc, eqToHom_trans]

/-- In the scaled model each side of (3.37) is the product of its seven vertex scalars times the
side in the unit model, and the unit-model side, conjugated to `𝟙_`, is `𝟙`: left side. -/
private theorem scaledModel_threeColorLhs (a b c : B) (hab : M a b = 3) (hbc : M b c = 3)
    (hac : M a c = 2) (C : B → B → K) :
    (unitWordIso [a, c, b, c, a, b]).inv ≫
      (threeColorLhs (R := SymmetricAlgebra K (Dual K h)) a b c hab hbc hac).eval
        (Realization.SoergelGenerators.scaledModel P v₀ (fun _ ↦ 1) (fun _ ↦ 1) C) ≫
          (unitWordIso [b, c, a, b, a, c]).hom =
      (C b c * C a b * C c a * C b a * C c b * C a c * C c a) • 𝟙 _ := by
  have hu : (unitWordIso [a, c, b, c, a, b]).inv ≫
      (threeColorLhs (R := SymmetricAlgebra K (Dual K h)) a b c hab hbc hac).eval
        (Realization.SoergelGenerators.unitModel P v₀) ≫ (unitWordIso [b, c, a, b, a, c]).hom =
      𝟙 _ := by
    simp only [threeColorLhs, PlanarGraph.eval, StringDiagram.eval, GraphPiece.hexVertex,
      GraphPiece.crossVertex, eval_ofEq, unitModel_eval_vertex, eqToHom_trans]
    dsimp only [Realization.SoergelGenerators.unitModel, StringDiagram.layerHom,
      StringDiagram.tensorWordAppend, StringDiagram.tensorWord, unitWordIso, List.cons_append,
      List.nil_append, List.append]
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
      whiskerLeftIso_inv, Iso.refl_hom, Iso.refl_inv]
    repeat erw [eqToHom_refl]
    monoidal
  have hs : (threeColorLhs (R := SymmetricAlgebra K (Dual K h)) a b c hab hbc hac).eval
      (Realization.SoergelGenerators.scaledModel P v₀ (fun _ ↦ 1) (fun _ ↦ 1) C) =
      (C b c * C a b * C c a * C b a * C c b * C a c * C c a) •
        (threeColorLhs (R := SymmetricAlgebra K (Dual K h)) a b c hab hbc hac).eval
          (Realization.SoergelGenerators.unitModel P v₀) := by
    simp only [threeColorLhs, PlanarGraph.eval, StringDiagram.eval, GraphPiece.hexVertex,
      GraphPiece.crossVertex, eval_ofEq, scaledModel_eval_vertex]
    dsimp only [scaledModel_obj]
    simp only [modCat_smul_comp, modCat_comp_smul, layerHom_smul, smul_smul]
    congr 1
    ring
  rw [hs]
  refine (modCat_conj_smul _ _ _ _).trans ?_
  exact congrArg (_ • ·) hu

/-- The right side of (3.37) in the scaled model, as for `scaledModel_threeColorLhs`. -/
private theorem scaledModel_threeColorRhs (a b c : B) (hab : M a b = 3) (hbc : M b c = 3)
    (hac : M a c = 2) (C : B → B → K) :
    (unitWordIso [a, c, b, c, a, b]).inv ≫
      (threeColorRhs (R := SymmetricAlgebra K (Dual K h)) a b c hab hbc hac).eval
        (Realization.SoergelGenerators.scaledModel P v₀ (fun _ ↦ 1) (fun _ ↦ 1) C) ≫
          (unitWordIso [b, c, a, b, a, c]).hom =
      (C a c * C c a * C b a * C c b * C a c * C b c * C a b) • 𝟙 _ := by
  have hu : (unitWordIso [a, c, b, c, a, b]).inv ≫
      (threeColorRhs (R := SymmetricAlgebra K (Dual K h)) a b c hab hbc hac).eval
        (Realization.SoergelGenerators.unitModel P v₀) ≫ (unitWordIso [b, c, a, b, a, c]).hom =
      𝟙 _ := by
    simp only [threeColorRhs, PlanarGraph.eval, StringDiagram.eval, GraphPiece.hexVertex,
      GraphPiece.crossVertex, eval_ofEq, unitModel_eval_vertex, eqToHom_trans]
    dsimp only [Realization.SoergelGenerators.unitModel, StringDiagram.layerHom,
      StringDiagram.tensorWordAppend, StringDiagram.tensorWord, unitWordIso, List.cons_append,
      List.nil_append, List.append]
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
      whiskerLeftIso_inv, Iso.refl_hom, Iso.refl_inv]
    repeat erw [eqToHom_refl]
    monoidal
  have hs : (threeColorRhs (R := SymmetricAlgebra K (Dual K h)) a b c hab hbc hac).eval
      (Realization.SoergelGenerators.scaledModel P v₀ (fun _ ↦ 1) (fun _ ↦ 1) C) =
      (C a c * C c a * C b a * C c b * C a c * C b c * C a b) •
        (threeColorRhs (R := SymmetricAlgebra K (Dual K h)) a b c hab hbc hac).eval
          (Realization.SoergelGenerators.unitModel P v₀) := by
    simp only [threeColorRhs, PlanarGraph.eval, StringDiagram.eval, GraphPiece.hexVertex,
      GraphPiece.crossVertex, eval_ofEq, scaledModel_eval_vertex]
    dsimp only [scaledModel_obj]
    simp only [modCat_smul_comp, modCat_comp_smul, layerHom_smul, smul_smul]
    congr 1
    ring
  rw [hs]
  refine (modCat_conj_smul _ _ _ _).trans ?_
  exact congrArg (_ • ·) hu

end ScaledThreeColor

variable {B : Type u} {M : CoxeterMatrix B} {h : Type w} [AddCommGroup h] [Module ℚ h]
  [Module.Free ℚ h] [Module.Finite ℚ h]

open Classical in
/-- Three-colour associativity (3.37) fails in a model: in the scaled unit model over any
realization, with `2m_st`-valent vertex scalars `c_ac = 2` and `c_st = 1` otherwise, the left side
calls the vertices `(b,c), (a,b), (c,a), (b,a), (c,b), (a,c), (c,a)` (scalar `2`) and the right
side `(a,c), (c,a), (b,a), (c,b), (a,c), (b,c), (a,b)` (scalar `4`), while both unscaled sides
are the same canonical isomorphism. -/
theorem Realization.SoergelGenerators.not_threeColorAssociativity_scaledModel
    (P : M.Realization ℚ h) (v₀ : h) (a b c : B) (hab : M a b = 3) (hbc : M b c = 3)
    (hac : M a c = 2) :
    ¬ (Realization.SoergelGenerators.scaledModel P v₀ (fun _ ↦ 1) (fun _ ↦ 1)
      (fun s t ↦ if s = a ∧ t = c then 2 else 1)).ThreeColorAssociativity a b c hab hbc hac := by
  intro H
  have hab' : a ≠ b := by rintro rfl; rw [M.diagonal] at hab; omega
  have hbc' : b ≠ c := by rintro rfl; rw [M.diagonal] at hbc; omega
  have hac' : a ≠ c := by rintro rfl; rw [M.diagonal] at hac; omega
  have e := scaledModel_threeColorLhs P v₀ a b c hab hbc hac
    (fun s t ↦ if s = a ∧ t = c then 2 else 1)
  rw [show (threeColorLhs (R := SymmetricAlgebra ℚ (Dual ℚ h)) a b c hab hbc hac).eval
      (Realization.SoergelGenerators.scaledModel P v₀ (fun _ ↦ 1) (fun _ ↦ 1)
        (fun s t ↦ if s = a ∧ t = c then 2 else 1)) =
    (threeColorRhs (R := SymmetricAlgebra ℚ (Dual ℚ h)) a b c hab hbc hac).eval
      (Realization.SoergelGenerators.scaledModel P v₀ (fun _ ↦ 1) (fun _ ↦ 1)
        (fun s t ↦ if s = a ∧ t = c then 2 else 1)) from H,
    scaledModel_threeColorRhs] at e
  have := congrArg (fun φ : 𝟙_ (ModuleCat.{0} ℚ) ⟶ 𝟙_ _ ↦ φ.hom (by exact (1 : ℚ))) e
  simp [hbc', hac', hab'.symm, hac'.symm] at this
  norm_num at this

end CoxeterMatrix

namespace MvPolynomial

variable {k : Type*} [CommRing k] {n : ℕ}

private theorem adjacentDemazure_one (i : Fin n) : adjacentDemazure k n i 1 = 0 := by
  simp [adjacentDemazure, Polynomial.divXLinear, Polynomial.divX_one]

/-- Forcing `f ⊗ 1` leaves it unchanged (`P_i(1) = 1`, `∂_i(1) = 0`). -/
theorem adjacentForce_tmul_one (i : Fin n) (f : MvPolynomial (Fin (n + 1)) k) :
    adjacentForce k n i (f ⊗ₜ 1) = f ⊗ₜ 1 := by
  simp [adjacentForce, adjacentProjection, adjacentDemazure_one]

/-- Forcing `1 ⊗ x_i` leaves `1 ⊗ x_i` (`P_i(x_i) = 0`, `∂_i(x_i) = 1`). -/
theorem adjacentForce_one_tmul_X (i : Fin n) :
    adjacentForce k n i (1 ⊗ₜ X i.castSucc) =
      (1 : MvPolynomial (Fin (n + 1)) k) ⊗ₜ X i.castSucc := by
  simp [adjacentForce, adjacentProjection_X_castSucc, adjacentDemazure_X_castSucc]

/-- An `s_i`-invariant polynomial (`∂_i g = 0`) slides: `f ⊗ g ↦ f g ⊗ 1`. -/
theorem adjacentForce_slide (i : Fin n) (f g : MvPolynomial (Fin (n + 1)) k)
    (hg : adjacentDemazure k n i g = 0) : adjacentForce k n i (f ⊗ₜ g) = (f * g) ⊗ₜ 1 := by
  simp [adjacentForce, adjacentProjection, hg]

/-- In `R ⊗_{R_I} R` an `R_I`-invariant polynomial slides across the tensor. -/
theorem parabolicTensor_slide (I : Set (Fin n)) (f : MvPolynomial (Fin (n + 1)) k)
    (hf : f ∈ adjacentInvariants k n I) :
    (Ideal.Quotient.mk _ (f ⊗ₜ 1) : ParabolicTensor k n I) = Ideal.Quotient.mk _ (1 ⊗ₜ f) :=
  Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨f, hf, rfl⟩)

/-- `ij → w` sends the 1-tensor to the 1-tensor. -/
theorem distantToW_one (i j : Fin n) :
    distantToW k n i j ((1 ⊗ₜ 1) ⊗ₜ 1) = Ideal.Quotient.mk _ (1 ⊗ₜ 1) := by
  simp [distantToW, adjacentForce_tmul_one]

/-- `ij → w` sends `1 ⊗ x_i ⊗ 1` to `1 ⊗ x_i`: `x_i` is forced across the `i`-tensor, not slid. -/
theorem distantToW_X (i j : Fin n) :
    distantToW k n i j ((1 ⊗ₜ X i.castSucc) ⊗ₜ 1) = Ideal.Quotient.mk _ (1 ⊗ₜ X i.castSucc) := by
  simp [distantToW, adjacentForce_one_tmul_X]

/-- The two adjacent images sum to `x_{i+1} ⊗ 1 + 1 ⊗ x_{i+1}`. -/
theorem adjacentWImages_add (i j : Fin n) (hij : (j : ℕ) = i + 1) :
    (adjacentWImages k n i j hij).1 + (adjacentWImages k n i j hij).2 =
      Ideal.Quotient.mk _ (X i.succ ⊗ₜ 1 + 1 ⊗ₜ X i.succ) := by
  simp only [adjacentWImages, ← map_add]
  congr 1
  simp only [add_tmul, tmul_add]
  abel

/-- `x_0 + x_1 + x_2` is invariant under `s_0` and `s_1` in `ℚ[x_0, x_1, x_2]`. -/
theorem sum_X_mem_adjacentInvariants :
    (X 0 + X 1 + X 2 : MvPolynomial (Fin 3) ℚ) ∈ adjacentInvariants ℚ 2 {0, 1} := by
  change ∀ g ∈ {g | ∃ i ∈ ({0, 1} : Set (Fin 2)), g = Equiv.swap i.castSucc i.succ},
    rename g (X 0 + X 1 + X 2 : MvPolynomial (Fin 3) ℚ) = X 0 + X 1 + X 2
  rintro g ⟨i, hi, rfl⟩
  rcases hi with rfl | rfl <;> simp [Equiv.swap_apply_def] <;> ring

/-- For `i = 0`, `j = 1` the first adjacent image is also `1 ⊗ (x_0 + x_1) - x_2 ⊗ 1`, sliding
`x_0 + x_1 + x_2 ∈ R_{0,1}`. -/
theorem adjacentWImages_fst_eq :
    (adjacentWImages ℚ 2 0 1 rfl).1 = Ideal.Quotient.mk _ (1 ⊗ₜ (X 0 + X 1) - X 2 ⊗ₜ 1) := by
  have h := parabolicTensor_slide {0, 1} _ sum_X_mem_adjacentInvariants
  simp only [adjacentWImages]
  rw [Ideal.Quotient.eq] at h ⊢
  convert h using 1
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, add_tmul, tmul_add]
  abel

section RelativeTensor

variable (k n) (I : Set (Fin n))

local notation "𝓐" => MvPolynomial (Fin (n + 1)) k

/-- The map `R ⊗_k R → R ⊗[R_I] R`, `f ⊗ g ↦ f ⊗ g`. -/
noncomputable abbrev tensorToRel : 𝓐 ⊗[k] 𝓐 →+* 𝓐 ⊗[adjacentInvariants k n I] 𝓐 :=
  (Algebra.TensorProduct.mapOfCompatibleSMul (adjacentInvariants k n I) k k 𝓐 𝓐).toRingHom

/-- The generators `f ⊗ 1 - 1 ⊗ f` (`f ∈ R_I`) lie in the kernel of `R ⊗_k R → R ⊗[R_I] R`. -/
theorem span_le_ker_tensorToRel :
    Ideal.span ((fun f ↦ f ⊗ₜ[k] (1 : 𝓐) - 1 ⊗ₜ f) '' (adjacentInvariants k n I : Set 𝓐)) ≤
      RingHom.ker (tensorToRel k n I) := by
  rw [Ideal.span_le]
  rintro _ ⟨f, hf, rfl⟩
  have e : f = (⟨f, hf⟩ : adjacentInvariants k n I) • (1 : 𝓐) := by
    rw [Subalgebra.smul_def, smul_eq_mul, mul_one]
  simp only [SetLike.mem_coe, RingHom.mem_ker, tensorToRel, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, map_sub, Algebra.TensorProduct.mapOfCompatibleSMul_tmul, sub_eq_zero]
  rw [e, TensorProduct.smul_tmul]

/-- The quotient map `R ⊗_k R → R ⊗[R_I] R` to Mathlib's relative tensor product, through
`ParabolicTensor`. -/
noncomputable def parabolicTensorToRel :
    ParabolicTensor k n I →+* 𝓐 ⊗[adjacentInvariants k n I] 𝓐 :=
  Ideal.Quotient.lift _ (tensorToRel k n I) fun _ ha ↦ span_le_ker_tensorToRel k n I ha

/-- The map `R ⊗[R_I] R → ParabolicTensor`, `f ⊗ g ↦ [f ⊗ g]`. -/
noncomputable def parabolicTensorOfRel :
    𝓐 ⊗[adjacentInvariants k n I] 𝓐 →ₐ[adjacentInvariants k n I] ParabolicTensor k n I :=
  Algebra.TensorProduct.lift
    ((Ideal.Quotient.mkₐ _ _).comp (Algebra.TensorProduct.includeLeft (R := k) (B := 𝓐)))
    { toRingHom := (Ideal.Quotient.mk _).comp
        (Algebra.TensorProduct.includeRight (R := k) (A := 𝓐)).toRingHom
      commutes' := fun s ↦ by
        have hmem : (s : 𝓐) ⊗ₜ[k] (1 : 𝓐) - 1 ⊗ₜ (s : 𝓐) ∈ Ideal.span
            ((fun f ↦ f ⊗ₜ[k] (1 : 𝓐) - 1 ⊗ₜ f) '' (adjacentInvariants k n I : Set 𝓐)) :=
          Ideal.subset_span ⟨s, s.2, rfl⟩
        exact (Ideal.Quotient.eq.mpr hmem).symm }
    (fun a b ↦ @Commute.all (ParabolicTensor k n I) _ _ _)

/-- `ParabolicTensor k n I` (`R ⊗_k R` modulo `f ⊗ 1 - 1 ⊗ f`, `f ∈ R_I`) is ring-isomorphic to
Mathlib's relative tensor product `R ⊗[R_I] R`, by `[f ⊗ g] ↦ f ⊗ g`. -/
noncomputable def parabolicTensorEquiv :
    ParabolicTensor k n I ≃+* 𝓐 ⊗[adjacentInvariants k n I] 𝓐 where
  toFun := parabolicTensorToRel k n I
  invFun := parabolicTensorOfRel k n I
  left_inv x := by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [parabolicTensorToRel, parabolicTensorOfRel, Ideal.Quotient.lift_mk,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Algebra.TensorProduct.mapOfCompatibleSMul_tmul]
      change Ideal.Quotient.mk _ (a ⊗ₜ[k] (1 : 𝓐)) * Ideal.Quotient.mk _ ((1 : 𝓐) ⊗ₜ[k] b) = _
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add y z hy hz => simp only [map_add, hy, hz]
  right_inv y := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [parabolicTensorOfRel]
      change parabolicTensorToRel k n I (Ideal.Quotient.mk _ (a ⊗ₜ[k] (1 : 𝓐)) *
        Ideal.Quotient.mk _ ((1 : 𝓐) ⊗ₜ[k] b)) = _
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      simp [parabolicTensorToRel]
    | add y z hy hz => simp only [map_add, hy, hz]
  map_mul' := map_mul _
  map_add' := map_add _

/-- The isomorphism sends `[f ⊗ g]` to `f ⊗ g`. -/
theorem parabolicTensorEquiv_mk_tmul (f g : 𝓐) :
    parabolicTensorEquiv k n I (Ideal.Quotient.mk _ (f ⊗ₜ g)) = f ⊗ₜ g := by
  simp [parabolicTensorEquiv, parabolicTensorToRel]

end RelativeTensor

end MvPolynomial

namespace SoergelRelationsSanity

open CoxeterMatrix

noncomputable section

section Inhabitants

attribute [local instance] CategoryTheory.endofunctorMonoidalCategory

variable {M : ModuleCat.{0} Q}

/-- Associativity of the merge on components (`σ α = -α`). -/
theorem assoc_aux (a d g f : M) :
    α • (α • (a - d) - α • (g - f)) = α • (α • (a - g) - σ α • (f - d)) := by
  rw [σ_α, neg_smul, sub_neg_eq_add, ← smul_sub, ← smul_add]
  congr 2
  abel

/-- `α² = 1`. -/
theorem αα (m : M) : α • α • m = m := by
  rw [smul_smul, α_mul_α, one_smul]

/-- `σ(α) (0 - α m) = m`. -/
theorem σαα (m : M) : σ α • (0 - α • m) = m := by
  rw [σ_α, zero_sub, smul_neg, neg_smul, neg_neg, αα]

/-- `α (0 - σ(α) m) = m`. -/
theorem ασα (m : M) : α • (0 - σ α • m) = m := by
  rw [σ_α, zero_sub, neg_smul, neg_neg, αα]

/-- `α (α m - 0) = m`. -/
theorem αα0 (m : M) : α • (α • m - 0) = m := by
  rw [sub_zero, αα]

/-- The definition of `gensA1` unfolded (`rfl`; the merge omitted; no comparison with
`R ⊗_{R^s} R`): `B_s` is `M ↦ M ⊕ M^σ`, the start dot is `m ↦ (α m, 0)`
(`α = x₀ - x₁ ↦ (1, -1)`), the end dot is `(a, c) ↦ a`, the split is `(u, v) ↦ ((u, v), (v, u))`,
and a box `f` acts by `f(1, 0)`-and-`f(0, 1)`, i.e. by `jQ f` (`x₀ ↦ (1, 0)`, `x₁ ↦ (0, 1)`). -/
theorem gensA1_identification (M : ModuleCat.{0} Q) (m : M) (x : Bf.obj M)
    (f : SymmetricAlgebra ℚ (Module.Dual ℚ (Fin 2 → ℚ))) :
    gensA1.obj 0 = Bf ∧ ((gensA1.startDot 0).app M).hom m = (α • m, 0) ∧
      ((gensA1.endDot 0).app M).hom x = x.1 ∧
      ((gensA1.split 0).app M).hom x = ((x.1, x.2), tw (un x.2, tw x.1)) ∧
      (((gensA1.box f : 𝟙_ CQ ⟶ 𝟙_ CQ)).app M).hom m = jQ f • m ∧
      α = jQ (xc 0 - xc 1) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  rw [map_sub, jQ_x0, jQ_x1]
  ext <;> simp [α]

/-- The Bott–Samelson generators of `DC_1` (`n = 1`, the only colour `0`) at the regular orbit
satisfy the one-colour Frobenius relations (3.1)–(3.9): `B_s = M ↦ M ⊕ M^σ` is a Frobenius
object, with merge `((a, c), (d, e)) ↦ (α⁻¹ (a - e), α⁻¹ (d - c))` (not a unitor).
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, relations (3.1)–(3.9),
printed pp. 17–18. -/
theorem frobeniusRelations_gensA1 : gensA1.FrobeniusRelations 0 := by
  constructor
  case assoc =>
    ext M y
    refine Prod.ext ?_ (ext_tw _ _ ?_)
    · exact assoc_aux y.1.1.1 (un (un y.1.2).2) (un (un y.2).2).1 (un (un y.2).1.2)
    · exact assoc_aux (un y.2).1.1 (un (un (un y.2).2).2) (un y.1.2).1 (un y.1.1.2)
  case unit =>
    ext M x
    refine Prod.ext ?_ (ext_tw _ _ ?_)
    · exact αα0 x.1
    · exact αα0 (un x.2)
  case unit' =>
    ext M x
    refine Prod.ext ?_ (ext_tw _ _ ?_)
    · exact αα0 x.1
    · exact ασα (un x.2)
  case zigzag =>
    ext M x
    refine Prod.ext ?_ (ext_tw _ _ ?_)
    · exact αα0 x.1
    · exact σαα (un x.2)
  case zigzag' =>
    ext M x
    refine Prod.ext ?_ (ext_tw _ _ ?_)
    · exact αα0 x.1
    · exact ασα (un x.2)
  case merge_twist =>
    ext M x
    refine Prod.ext (Prod.ext ?_ (ext_tw _ _ ?_)) (ext_tw _ _ (Prod.ext ?_ (ext_tw _ _ ?_)))
    · exact αα0 x.1
    · exact ασα (un x.2)
    · exact ασα (un x.2)
    · exact αα0 x.1
  case merge_twist' =>
    ext M x
    refine Prod.ext (Prod.ext ?_ (ext_tw _ _ ?_)) (ext_tw _ _ (Prod.ext ?_ (ext_tw _ _ ?_)))
    · exact αα0 x.1
    · exact σαα (un x.2)
    · exact αα0 (un x.2)
    · exact σαα x.1
  all_goals rfl

/-- `σ(α) (c - d) = α (d - c)`. -/
theorem σα_sub (c d : M) : σ α • (c - d) = α • (d - c) := by
  rw [σ_α, neg_smul, ← smul_neg, neg_sub]

/-- The Frobenius law at `gensA1` (not a field); EK printed p. 17, pdf p. 17: each `B_i`
carries a Frobenius structure in the category `SC_1`.
The law `(split ▷ B_s) ≫ α ≫ (B_s ◁ merge) = merge ≫ split`, and the start dot
is not `0`; together with the separation from the unit model on record
(`unitModel_frobeniusRelations`): at `gensA1` the needle `split ≫ merge` is `0`, while the unit
model's needle is `𝟙 ≠ 0`. -/
theorem frobeniusRelations_gensA1_first :
    (gensA1.split 0 ▷ gensA1.obj 0 ≫ (α_ _ _ _).hom ≫ gensA1.obj 0 ◁ gensA1.merge 0 =
        gensA1.merge 0 ≫ gensA1.split 0 ∧ gensA1.startDot 0 ≠ 0) ∧
    gensA1.NeedleRelation 0 ∧
      ¬ (Realization.SoergelGenerators.unitModel (Realization.Sanity.a1 ℚ)
        (1 : ℚ)).NeedleRelation 0 := by
  refine ⟨⟨?_, fun h ↦ ?_⟩, needleRelation_gensA1,
    Realization.SoergelGenerators.not_needleRelation_unitModel⟩
  · ext M y
    refine Prod.ext (Prod.ext ?_ (ext_tw _ _ ?_)) (ext_tw _ _ (Prod.ext ?_ (ext_tw _ _ ?_)))
    · rfl
    · exact σα_sub _ _
    · rfl
    · exact σα_sub _ _
  · have := congrArg (fun φ : 𝟭 (ModuleCat.{0} Q) ⟶ Bf ↦ (((φ.app (ModuleCat.of Q Q)).hom
      (by exact (1 : Q))).1 : Q)) h
    change α • (1 : Q) = 0 at this
    simp [α] at this

/-- The Bott–Samelson generators of `DC_1` (`n = 1`) at the regular orbit satisfy the dot
relations: the broken line is `x₀ · id - id · x₁` and the barbell is `x₀ - x₁`.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, eqs. (3.16)-(3.17),
printed p. 21, pdf p. 21 (relations involving a single colour). -/
theorem dotRelations_gensA1 : gensA1.DotRelations dc1A1_hP 0 := by
  constructor
  · ext M x
    refine Prod.ext ?_ (ext_tw _ _ ?_)
    · change α • x.1 = jQ (xc 0) • x.1 - jQ (xc 1) • x.1
      rw [jQ_x0, jQ_x1, ← sub_smul]
      congr 1
      ext <;> simp [α]
    · change (0 : M) = jQ (xc 0) • un x.2 - σ (jQ (xc 1)) • un x.2
      rw [jQ_x0, jQ_x1]
      exact (sub_self _).symm
  · refine end_ext fun M m ↦ ?_
    change α • m = jQ (xc 0) • m - jQ (xc 1) • m
    rw [jQ_x0, jQ_x1, ← sub_smul]
    congr 1
    ext <;> simp [α]

/-- At `gensA1` the broken line sends `(a, c)` to `(α a, 0)` (by unfolding), so it is not `𝟙`,
and the barbell is not `0`; and the second equality of (3.16): the broken line is
`id · x₀ - x₁ · id`; this is the same as (3.11), see printed p. 21, pdf p. 21. This separates
`gensA1` from the unit model on record (`dotRelations_unitModel`, where the broken line is `𝟙`).
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, eqs. (3.16)-(3.17),
printed p. 21, pdf p. 21 (the last relation that involves a single color). -/
theorem dotRelations_gensA1_first :
    (∀ (M : ModuleCat.{0} Q) (x : Bf.obj M),
      ((gensA1.endDot 0 ≫ gensA1.startDot 0).app M).hom x = (α • x.1, 0)) ∧
    gensA1.endDot 0 ≫ gensA1.startDot 0 ≠ 𝟙 _ ∧ gensA1.startDot 0 ≫ gensA1.endDot 0 ≠ 0 ∧
    gensA1.endDot 0 ≫ gensA1.startDot 0 =
      gensA1.polyRight (xc 0) (gensA1.obj 0) - gensA1.polyLeft (xc 1) (gensA1.obj 0) := by
  refine ⟨fun _ _ ↦ rfl, fun h ↦ ?_, fun h ↦ ?_, ?_⟩
  · have := congrArg (fun φ : Bf ⟶ Bf ↦ (un ((φ.app (ModuleCat.of Q Q)).hom
      (by exact (((0 : Q), (1 : Q)) : Q × Q) : Bf.obj (ModuleCat.of Q Q))).2 : Q)) h
    change (0 : Q) = 1 at this
    exact zero_ne_one this
  · have := congrArg (fun φ : 𝟭 (ModuleCat.{0} Q) ⟶ 𝟭 _ ↦
      ((φ.app (ModuleCat.of Q Q)).hom (by exact (1 : Q)) : Q)) h
    change α • (1 : Q) = 0 at this
    simp [α] at this
  · ext M x
    refine Prod.ext ?_ (ext_tw _ _ ?_)
    · change α • x.1 = jQ (xc 0) • x.1 - jQ (xc 1) • x.1
      rw [jQ_x0, jQ_x1, ← sub_smul]
      congr 1
      ext <;> simp [α]
    · change (0 : M) = σ (jQ (xc 0)) • un x.2 - jQ (xc 1) • un x.2
      rw [jQ_x0, jQ_x1]
      exact (sub_self _).symm

/-- The Bott–Samelson generators of `DC_1` (`n = 1`) at the regular orbit satisfy the polynomial
slides: `x₀ + x₁ ↦ (1, 1)` and `x₀ x₁ ↦ 0` are swap-fixed (no far coordinate for `n = 1`).
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, relations (3.11)-(3.13),
printed p. 20, pdf p. 20; for `B_i` itself, Remark 2.6, printed p. 8, pdf p. 8: such a polynomial
moves from one side of the `i`-strand to the other with no extra terms. -/
theorem slideRelations_gensA1 : gensA1.PolynomialSlideRelations dc1A1_hP 0 := by
  refine ⟨?_, ?_, fun j h0 h1 ↦ ?_⟩
  · ext M x
    refine Prod.ext rfl (ext_tw _ _ ?_)
    change jQ (xc 0 + xc 1) • un x.2 = σ (jQ (xc 0 + xc 1)) • un x.2
    rw [map_add, jQ_x0, jQ_x1]
    congr 1
    ext <;> simp [σ]
  · ext M x
    refine Prod.ext rfl (ext_tw _ _ ?_)
    change jQ (xc 0 * xc 1) • un x.2 = σ (jQ (xc 0 * xc 1)) • un x.2
    rw [map_mul, jQ_x0, jQ_x1]
    congr 1
    ext <;> simp [σ]
  · fin_cases j <;> simp_all

/-- Every `f` with `σ (jQ f) = jQ f` slides across `B_0` at `gensA1` (that `s`-invariant `f`
satisfy this is not proved here); and the slide is not free: `x₀` alone does not slide, and the
start dot is not `0` (unlike the swap model on record,
`polynomialSlideRelations_swapModel`, whose dots are all `0`).
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, relations (3.11)-(3.13),
printed p. 20, pdf p. 20; for `B_i` itself, Remark 2.6, printed p. 8, pdf p. 8, where the
polynomial moves to the other side with no extra term. -/
theorem slideRelations_gensA1_first :
    (∀ f, σ (jQ f) = jQ f → gensA1.polyLeft f (gensA1.obj 0) = gensA1.polyRight f (gensA1.obj 0))
      ∧ gensA1.polyLeft (xc 0) (gensA1.obj 0) ≠ gensA1.polyRight (xc 0) (gensA1.obj 0) ∧
      gensA1.startDot 0 ≠ 0 := by
  refine ⟨fun f hf ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · ext M x
    refine Prod.ext rfl (ext_tw _ _ ?_)
    change jQ f • un x.2 = σ (jQ f) • un x.2
    rw [hf]
  · have := congrArg (fun φ : Bf ⟶ Bf ↦ (un ((φ.app (ModuleCat.of Q Q)).hom
      (by exact (((0 : Q), (1 : Q)) : Q × Q) : Bf.obj (ModuleCat.of Q Q))).2 : Q)) h
    change jQ (xc 0) • (1 : Q) = σ (jQ (xc 0)) • (1 : Q) at this
    rw [jQ_x0] at this
    simp [σ] at this
  · have := congrArg (fun φ : 𝟭 (ModuleCat.{0} Q) ⟶ Bf ↦ (((φ.app (ModuleCat.of Q Q)).hom
      (by exact (1 : Q))).1 : Q)) h
    change α • (1 : Q) = 0 at this
    simp [α] at this

/-- The coordinate `x_j` of `𝔥 = ℚ³`. -/
abbrev xc3 (j : Fin 3) : SymmetricAlgebra ℚ (Module.Dual ℚ (Fin 3 → ℚ)) :=
  SymmetricAlgebra.ι ℚ _ (LinearMap.proj (R := ℚ) (φ := fun _ ↦ ℚ) j)

/-- Evaluation of `R = ℚ[x₀, x₁, x₂]` at two points `p, q ∈ ℚ³`, valued in `Q = ℚ × ℚ`. -/
def jQ3 (p q : Fin 3 → ℚ) : SymmetricAlgebra ℚ (Module.Dual ℚ (Fin 3 → ℚ)) →ₐ[ℚ] Q :=
  SymmetricAlgebra.lift ((LinearMap.applyₗ p).prod (LinearMap.applyₗ q))

/-- `x_j ↦ (p j, q j)`. -/
theorem jQ3_xc3 (p q : Fin 3 → ℚ) (j : Fin 3) : jQ3 p q (xc3 j) = (p j, q j) := by
  simp [jQ3]

/-- The Bott–Samelson generators of the colour `0` of `DC_1` for `n = 2` (Elias–Khovanov's
realization `dcRealization ℚ 2` on `𝔥 = ℚ³`) at the two points `p, q` (`R → Q`, `f ↦ (f p, f q)`):
`B_0` is `M ↦ M ⊕ M^σ`, with the dots, trivalent vertices of `gensA1` and boxes acting by
`(f p, f q)`; the `6`-valent vertices are `0`. When `q = s_0 p` and `p 0 - p 1 = 1` this is
(not proved here) `B_0 = R ⊗_{R^{s_0}} R` at the `s_0`-orbit `{p, q}`; the other colour
carries the same data and is not used. -/
def gensA2At (p q : Fin 3 → ℚ) : (SoergelDC1A2.dcRealization ℚ 2).SoergelGenerators CQ where
  obj _ := Bf
  box := boxQ.comp (jQ3 p q)
  startDot _ := startDotT
  endDot _ := endDotT
  merge _ := mergeT
  split _ := splitT
  vertex _ _ _ _ := 0

/-- The Bott–Samelson generators of the colour `0` of `DC_1` (`n = 2`) at the regular
`s_0`-orbit `{(1, 0, 1), (0, 1, 1)}`: `x₀ ↦ (1, 0)`, `x₁ ↦ (0, 1)`, the far `x₂ ↦ (1, 1)`. -/
abbrev gensA2 : (SoergelDC1A2.dcRealization ℚ 2).SoergelGenerators CQ :=
  gensA2At ![1, 0, 1] ![0, 1, 1]

/-- A polynomial slides across `B_0` in `gensA2At p q` when its two values are swapped into
each other, i.e. `f p = f q`. -/
theorem gensA2At_slide (p q : Fin 3 → ℚ) (f : SymmetricAlgebra ℚ (Module.Dual ℚ (Fin 3 → ℚ)))
    (hf : σ (jQ3 p q f) = jQ3 p q f) :
    (gensA2At p q).polyLeft f ((gensA2At p q).obj 0) =
      (gensA2At p q).polyRight f ((gensA2At p q).obj 0) := by
  ext M x
  refine Prod.ext rfl (ext_tw _ _ ?_)
  change jQ3 p q f • un x.2 = σ (jQ3 p q f) • un x.2
  rw [hf]

/-- The Bott–Samelson generators of the colour `0` of `DC_1` for `n = 2`
at the regular `s_0`-orbit satisfy the polynomial slides, the far slide (3.13) not vacuous
(`j = 2`); all three act as scalars of `ℚ`, since `Q^σ = ℚ`: `x₀ + x₁ ↦ (1, 1)`, `x₀ x₁ ↦ 0`
and the far coordinate `x₂ ↦ (1, 1)` are swap-fixed.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, relations (3.11)-(3.13),
printed p. 20, pdf p. 20, the polynomial slides; for `B_i` itself, Remark 2.6,
printed p. 8, pdf p. 8: a polynomial fixed by `s_i` acts in the same way
from the left and from the right. -/
theorem slideRelations_gensA2 :
    gensA2.PolynomialSlideRelations (SoergelDC1A2.dcRealization_hP ℚ 2) 0 := by
  refine ⟨gensA2At_slide _ _ _ ?_, gensA2At_slide _ _ _ ?_, fun j h0 h1 ↦ ?_⟩
  · rw [map_add, jQ3_xc3, jQ3_xc3]
    ext <;> simp [σ]
  · rw [map_mul, jQ3_xc3, jQ3_xc3]
    ext <;> simp [σ]
  · have hj : j = 2 := by fin_cases j <;> simp_all
    subst hj
    refine gensA2At_slide _ _ _ ?_
    rw [jQ3_xc3]
    ext <;> simp [σ]

/-- Every `f` in the subalgebra generated by `x₀ + x₁`, `x₀ x₁` and `x₂` slides across `B_0` at
`gensA2` (proved from the values of the three at the orbit; that this subalgebra is the
`s_0`-invariants is not proved here); `x₀` alone does not slide at `gensA2`; and the failing
competitor: at the pair of points `(1, 0, 1), (0, 1, 0)` (not an `s_0`-orbit; far `x₂ ↦ (1, 0)`,
not swap-fixed) the slide relations fail; the proof shows that the far slide (3.13), as we read and formalise it, fails in Lean.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, relations (3.11)-(3.13),
printed p. 20, pdf p. 20 (the slide relations); for `B_i` itself, Remark 2.6,
printed p. 8, pdf p. 8 (an `s_i`-invariant polynomial moves from one side of `B_i` to the other
with no extra term). -/
theorem slideRelations_gensA2_first :
    (∀ f ∈ Algebra.adjoin ℚ {xc3 0 + xc3 1, xc3 0 * xc3 1, xc3 2},
      gensA2.polyLeft f (gensA2.obj 0) = gensA2.polyRight f (gensA2.obj 0)) ∧
    gensA2.polyLeft (xc3 0) (gensA2.obj 0) ≠ gensA2.polyRight (xc3 0) (gensA2.obj 0) ∧
    ¬ (gensA2At ![1, 0, 1] ![0, 1, 0]).PolynomialSlideRelations
      (SoergelDC1A2.dcRealization_hP ℚ 2) 0 := by
  refine ⟨fun f hf ↦ ?_, fun h ↦ ?_, fun hS ↦ ?_⟩
  · have hle : Algebra.adjoin ℚ {xc3 0 + xc3 1, xc3 0 * xc3 1, xc3 2} ≤
        AlgHom.equalizer (((AlgHom.snd ℚ ℚ ℚ).prod (AlgHom.fst ℚ ℚ ℚ)).comp
          (jQ3 ![1, 0, 1] ![0, 1, 1])) (jQ3 ![1, 0, 1] ![0, 1, 1]) := by
      refine Algebra.adjoin_le ?_
      rintro _ (rfl | rfl | rfl) <;>
        simp only [SetLike.mem_coe, AlgHom.mem_equalizer, AlgHom.comp_apply, AlgHom.prod_apply,
          map_add, map_mul, jQ3_xc3] <;> ext <;> simp
    exact gensA2At_slide _ _ f (hle hf)
  · have := congrArg (fun φ : Bf ⟶ Bf ↦ (un ((φ.app (ModuleCat.of Q Q)).hom
      (by exact (((0 : Q), (1 : Q)) : Q × Q) : Bf.obj (ModuleCat.of Q Q))).2 : Q)) h
    change jQ3 ![1, 0, 1] ![0, 1, 1] (xc3 0) • (1 : Q) =
      σ (jQ3 ![1, 0, 1] ![0, 1, 1] (xc3 0)) • (1 : Q) at this
    rw [jQ3_xc3] at this
    simp [σ] at this
  have h := congrArg (fun φ : Bf ⟶ Bf ↦ (un ((φ.app (ModuleCat.of Q Q)).hom
    (by exact (((0 : Q), (1 : Q)) : Q × Q) : Bf.obj (ModuleCat.of Q Q))).2 : Q))
    (hS.slide_far 2 (by decide) (by decide))
  change jQ3 ![1, 0, 1] ![0, 1, 0] (xc3 2) • (1 : Q) =
    σ (jQ3 ![1, 0, 1] ![0, 1, 0] (xc3 2)) • (1 : Q) at h
  rw [jQ3_xc3] at h
  simp [σ] at h

/-- The swap model at `v = ((1,0), (0,1))` over the realization `dcRealization (ℚ × ℚ) 1` of
`DC_1` satisfies the slide relations: `polynomialSlideRelations_swapModel` at a closed
realization. -/
theorem polynomialSlideRelations_swapModel_dc1 :
    (Realization.SoergelGenerators.swapModel (SoergelDC1A2.dcRealization (ℚ × ℚ) 1)
      ![(1, 0), (0, 1)]).PolynomialSlideRelations (SoergelDC1A2.dcRealization_hP (ℚ × ℚ) 1) 0 :=
  Realization.SoergelGenerators.polynomialSlideRelations_swapModel _ _

/-- A non-instance of the witness's kind: the data of `gensA2At`
(dots still scaled by `(1, -1)`, so not the Bott–Samelson dots) at the `s_0`-orbit `(2, 0, 1)`,
`(0, 2, 1)` fail the dot relations of the colour `0`, since the barbell is `α = (1, -1)` while
`x₀ - x₁ ↦ (2, -2)`. -/
theorem not_dotRelations_gensA2At :
    ¬ (gensA2At ![2, 0, 1] ![0, 2, 1]).DotRelations (SoergelDC1A2.dcRealization_hP ℚ 2) 0 := by
  intro hD
  have h := congrArg (fun φ : 𝟙_ CQ ⟶ 𝟙_ CQ ↦
    ((φ.app (ModuleCat.of Q Q)).hom (by exact (1 : Q)) : Q)) hD.barbell
  change α • (1 : Q) = jQ3 ![2, 0, 1] ![0, 2, 1] (xc3 0) • (1 : Q) -
    jQ3 ![2, 0, 1] ![0, 2, 1] (xc3 1) • (1 : Q) at h
  rw [jQ3_xc3, jQ3_xc3] at h
  have h1 := congrArg Prod.fst h
  norm_num [α] at h1

end Inhabitants

end

end SoergelRelationsSanity

