import Canon.RepresentationTheory.Soergel.Diagrammatic.Width
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.End

open Module CategoryTheory MonoidalCategory CoxeterMatrix

noncomputable section

namespace RT.Witnesses.RepresentationTheory.Soergel.Diagrammatic.Width

attribute [local instance] CategoryTheory.endofunctorMonoidalCategory

/-- The scalars `Q = ℚ × ℚ`: functions on the regular orbit `{(1, 0), (0, 1)}` of `S₂` on `ℚ²`. -/
abbrev Q : Type := ℚ × ℚ

/-- The simple reflection acting on `Q`: the swap. -/
def σ : Q →+* Q := (RingEquiv.prodComm : ℚ × ℚ ≃+* ℚ × ℚ).toRingHom

/-- The root `α = x₀ - x₁ = (1, -1)`, its own inverse. -/
def α : Q := (1, -1)

/-- `σ` is an involution. -/
theorem σ_σ (q : Q) : σ (σ q) = q := rfl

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

/-- The Bott–Samelson generators of `DC_1` (`n = 1`) at the generic point. -/
def gensA1 : dc1A1.SoergelGenerators CQ where
  obj _ := Bf
  box := boxQ.comp jQ
  startDot _ := startDotT
  endDot _ := endDotT
  merge _ := mergeT
  split _ := splitT
  vertex s t h _ := (h (Subsingleton.elim s t)).elim

/-- The polynomial ring `R = ℚ[x₀, x₁] = Sym(𝔥^*)` of `DC_1`, the box labels. -/
abbrev RA1 : Type := SymmetricAlgebra ℚ (Dual ℚ (Fin 2 → ℚ))

/-- The colour `s` of `A₁`. -/
abbrev s₀ : Fin 1 := 0

/-- Split, then an end dot on the right strand: `B_s → B_s B_s → B_s` (positive, then
negative). -/
abbrev splitDotGraph : (CoxeterMatrix.A 1).PlanarGraph RA1 [s₀] [s₀] :=
  .layer [] (GraphPiece.split s₀) [] (.layer [s₀] (GraphPiece.endDot s₀) [] (.id _))

/-- The split-then-dot graph is not negative-positive (width `1 → 2 → 1`). -/
theorem not_isNegativePositive_splitDotGraph : ¬splitDotGraph.IsNegativePositive := by
  simp [PlanarGraph.IsNegativePositive, PlanarGraph.IsNonNegative, GraphPiece.sign]; decide

/-- The counit relation in the model: split, then an end dot on the right strand, is the
identity of `B_s`. -/
theorem eval_splitDotGraph :
    splitDotGraph.eval gensA1 = 𝟙 (StringDiagram.tensorWord gensA1.obj [s₀]) := by
  ext M x
  rfl

/-- The identity graph on `B_s` as a Soergel graph. -/
def idSoergelGraph : (CoxeterMatrix.A 1).SoergelGraph RA1 [s₀] [s₀] := ⟨.id [s₀], trivial⟩

/-- A negative-positive decomposition in Elias–Khovanov's `DC_1` for `A₁` (Bott–Samelson
generators at the generic point of `ℚ²`): the evaluation of the graph `splitDotGraph`,
which is not negative-positive, is `1 ·` the identity graph of `B_s`, which is.
See more: Elias–Williamson, *Soergel calculus*, §7.1, unnumbered, pdf p. 70. -/
def negativePositiveDecompositionSplitDot :
    NegativePositiveDecomposition gensA1 (splitDotGraph.eval gensA1) where
  coeff := Finsupp.single idSoergelGraph 1
  isNegativePositive d hd := by
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hd)]
    trivial
  sum_eval := by
    rw [Finsupp.sum_single_index (by simp), one_smul, eval_splitDotGraph]
    rfl

/-- The root `α_s = x₀ - x₁ ∈ R = Sym(𝔥^*)`, as a box label. -/
abbrev rootPoly : RA1 := SymmetricAlgebra.ι ℚ _ (dc1A1.root s₀)

/-- The box `α_s` acts on the regular orbit as `α = (1, -1)`. -/
theorem jQ_rootPoly : jQ rootPoly = α := by
  simp only [rootPoly, jQ, SymmetricAlgebra.lift_ι_apply]
  ext <;> simp [evQ, dc1A1, α]

/-- A barbell left of the `s`-strand: a start dot, then an end dot, `B_s → B_s B_s → B_s`
(positive, then negative). -/
abbrev barbellLeftGraph : (CoxeterMatrix.A 1).PlanarGraph RA1 [s₀] [s₀] :=
  .layer [] (GraphPiece.startDot s₀) [s₀] (.layer [] (GraphPiece.endDot s₀) [s₀] (.id _))

/-- The box `α_s` right of the `s`-strand (neutral). -/
abbrev boxRightGraph : (CoxeterMatrix.A 1).PlanarGraph RA1 [s₀] [s₀] :=
  .layer [s₀] (GraphPiece.poly rootPoly) [] (.id _)

/-- The broken `s`-strand: an end dot, then a start dot (negative, then positive). -/
abbrev brokenGraph : (CoxeterMatrix.A 1).PlanarGraph RA1 [s₀] [s₀] :=
  PlanarGraph.brokenEdge [] s₀ []

/-- The box `α_s` right of the strand, as a Soergel graph. -/
def boxRightSoergelGraph : (CoxeterMatrix.A 1).SoergelGraph RA1 [s₀] [s₀] :=
  ⟨boxRightGraph, rfl, trivial⟩

/-- The broken strand, as a Soergel graph. -/
def brokenSoergelGraph : (CoxeterMatrix.A 1).SoergelGraph RA1 [s₀] [s₀] :=
  ⟨brokenGraph, rfl, rfl, trivial⟩

/-- The barbell-left graph is not negative-positive (width `1 → 2 → 1`). -/
theorem not_isNegativePositive_barbellLeftGraph : ¬barbellLeftGraph.IsNegativePositive := by
  simp [PlanarGraph.IsNegativePositive, PlanarGraph.IsNonNegative, GraphPiece.sign]; decide

/-- The box right of the strand is negative-positive. -/
theorem isNegativePositive_boxRightGraph : boxRightGraph.IsNegativePositive := by
  simp [PlanarGraph.IsNegativePositive, GraphPiece.sign]

/-- The broken strand is negative-positive. -/
theorem isNegativePositive_brokenGraph : brokenGraph.IsNegativePositive := by
  simp [PlanarGraph.brokenEdge, PlanarGraph.IsNegativePositive, PlanarGraph.IsNonNegative,
    GraphPiece.sign]; decide

/-- The broken strand is not the box: their heights are `2` and `0`. -/
theorem brokenSoergelGraph_ne_boxRightSoergelGraph : brokenSoergelGraph ≠ boxRightSoergelGraph :=
  fun h ↦ absurd (congrArg (fun d ↦ d.1.height) h) (by decide)

variable {M : ModuleCat.{0} Q} (x : (StringDiagram.tensorWord gensA1.obj [s₀]).obj M)

/-- The barbell relation in the model: the barbell left of `B_s` is `α` on the left,
`(a, c) ↦ (α a, α c)`. -/
theorem eval_barbellLeftGraph_app :
    ((barbellLeftGraph.eval gensA1).app M).hom x = (α • x.1, tw (α • un x.2)) := rfl

/-- The box `α_s` right of `B_s` acts on `M ⊕ M^σ` as `jQ α_s`. -/
theorem eval_boxRightGraph_app :
    ((boxRightGraph.eval gensA1).app M).hom x = jQ rootPoly • x := rfl

/-- The broken strand is `(a, c) ↦ (α a, 0)`. -/
theorem eval_brokenGraph_app : ((brokenGraph.eval gensA1).app M).hom x = (α • x.1, 0) := rfl

/-- Polynomial forcing in the model: `α_s` left of the strand (the barbell) is
`s(α_s) = −α_s` right of it plus `∂_s(α_s) = 2` times the broken strand. -/
theorem eval_barbellLeftGraph :
    barbellLeftGraph.eval gensA1 =
      (-1 : ℚ) • boxRightGraph.eval gensA1 + (2 : ℚ) • brokenGraph.eval gensA1 := by
  ext M x
  simp only [NatTrans.app_add, NatTrans.app_smul, ModuleCat.hom_add, ModuleCat.hom_smul,
    LinearMap.add_apply, LinearMap.smul_apply, eval_barbellLeftGraph_app, eval_boxRightGraph_app,
    eval_brokenGraph_app, jQ_rootPoly]
  refine Prod.ext ?_ (ext_tw _ _ ?_)
  · change α • x.1 = algebraMap ℚ Q (-1) • (α • x.1) + algebraMap ℚ Q 2 • (α • x.1)
    have key : ∀ m : M,
        α • m = algebraMap ℚ Q (-1) • (α • m) + algebraMap ℚ Q 2 • (α • m) := by
      intro m
      rw [← add_smul, ← mul_smul]
      congr 1
      ext <;> norm_num [α]
    exact key x.1
  · change α • un x.2 = algebraMap ℚ Q (-1) • (σ α • un x.2) + algebraMap ℚ Q 2 • (0 : M)
    have key : ∀ m : M,
        α • m = algebraMap ℚ Q (-1) • (σ α • m) + algebraMap ℚ Q 2 • (0 : M) := by
      intro m
      rw [smul_zero, add_zero, ← mul_smul]
      congr 1
      ext <;> norm_num [σ, α]
    exact key (un x.2)

/-- The barbell left of `B_s` does not evaluate to the identity: on `Q ⊕ Q^σ` it sends
`(1, 0)` to `(α, 0)`. -/
theorem eval_barbellLeftGraph_ne_id :
    barbellLeftGraph.eval gensA1 ≠ 𝟙 (StringDiagram.tensorWord gensA1.obj [s₀]) := by
  intro h
  have e := eval_barbellLeftGraph_app (M := ModuleCat.of Q Q) ((1 : Q), tw 0)
  rw [h] at e
  have e₁ : (1 : Q) = α • (1 : Q) := congrArg Prod.fst e
  have e₂ := congrArg Prod.snd e₁
  norm_num [α] at e₂

/-- A negative-positive decomposition in Elias–Khovanov's `DC_1` for `A₁` (Bott–Samelson
generators at the generic point of `ℚ²`): the evaluation of the barbell left of `B_s`, which is
not negative-positive and not the identity, is `−1 ·` (the box `α_s` right of the strand)
`+ 2 ·` (the broken strand), both negative-positive (barbell relation, then polynomial forcing).
See more: Elias–Williamson, *Soergel calculus*, §7.1, unnumbered, pdf p. 70.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §4.1, unnumbered (cf. (3.16)).
Catalogue: rt-def-negative-positive-decomposition. -/
def negativePositiveDecompositionBarbellLeft :
    NegativePositiveDecomposition gensA1 (barbellLeftGraph.eval gensA1) where
  coeff := Finsupp.single boxRightSoergelGraph (-1) + Finsupp.single brokenSoergelGraph 2
  isNegativePositive d hd := by
    classical
    rcases Finset.mem_union.mp (Finsupp.support_add hd) with h | h <;>
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h)]
    · exact isNegativePositive_boxRightGraph
    · exact isNegativePositive_brokenGraph
  sum_eval := by
    rw [Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ add_smul _ _ _),
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
      eval_barbellLeftGraph]
    rfl

/-- The decomposition has coefficient `2` on the broken strand, a non-identity
negative-positive graph with a negative and a positive vertex. -/
theorem negativePositiveDecompositionBarbellLeft_coeff_broken :
    negativePositiveDecompositionBarbellLeft.coeff brokenSoergelGraph = 2 := by
  simp [negativePositiveDecompositionBarbellLeft,
    Finsupp.single_eq_of_ne brokenSoergelGraph_ne_boxRightSoergelGraph]

end RT.Witnesses.RepresentationTheory.Soergel.Diagrammatic.Width
