import Canon.Topology.VectorBundle.InnerProduct
import Canon.Lemmas.VectorBundle.FiberProduct
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Topology.VectorBundle.Riemannian

/-!
# Tests for inner products on real vector bundles

First properties of an inner product on a bundle (each form is nonnegative and definite, the
Cauchy–Schwarz inequality, continuity along continuous families of vectors), the continuity
condition in the form of a function on the subspace `{(v, w) : p(v) = p(w)}` of `E × E`, and
examples: a vector bundle of Mathlib with a finite-dimensional model fibre has
finite-dimensional fibres, a continuous Riemannian bundle of Mathlib carries the inner product
of its fibres, trivial bundles, a varying inner product on the trivial line bundle over the
line, a bundle over two points with fibres of dimensions `1` and `0`, and a family of inner
products that jumps and is not an inner product on the bundle.
-/

namespace VectorBundle.InnerProduct

open Bundle

noncomputable section

/-! ### First properties -/

section General

variable {B : Type*} [TopologicalSpace B] {F : Type*} {E : B → Type*}
  [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, FiniteDimensional ℝ (E x)]

/-- Each form is nonnegative on the diagonal. -/
theorem form_self_nonneg (b : InnerProduct F E) (x : B) (v : E x) : 0 ≤ b.form x v v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · exact (b.pos x v hv).le

/-- Each form is definite: `b_x(v, v) = 0` only for `v = 0`. -/
theorem form_self_eq_zero_iff (b : InnerProduct F E) (x : B) (v : E x) :
    b.form x v v = 0 ↔ v = 0 :=
  ⟨fun h => by_contra fun hv => (b.pos x v hv).ne' h, fun h => by simp [h]⟩

/-- The polarisation identity: the values `b_x(v, v)` determine the forms. -/
theorem form_add_self (b : InnerProduct F E) (x : B) (v w : E x) :
    b.form x (v + w) (v + w) = b.form x v v + 2 * b.form x v w + b.form x w w := by
  simp only [map_add, LinearMap.add_apply, b.symm x w v]
  ring

/-- The Cauchy–Schwarz inequality holds in every fibre. -/
theorem form_mul_form_le (b : InnerProduct F E) (x : B) (v w : E x) :
    b.form x v w * b.form x v w ≤ b.form x v v * b.form x w w := by
  have h := LinearMap.BilinForm.apply_mul_apply_le_of_forall_zero_le (b.form x)
    (b.form_self_nonneg x) v w
  rwa [b.symm x w v] at h

/-- The inner product of two continuous families of vectors lying over the same points is a
continuous function; in particular `x ↦ b_x(s x, t x)` is continuous for continuous sections
`s` and `t`. -/
theorem continuous_form_comp (b : InnerProduct F E) {M : Type*} [TopologicalSpace M] {f : M → B}
    {v w : ∀ m, E (f m)} (hv : Continuous fun m => (⟨f m, v m⟩ : TotalSpace F E))
    (hw : Continuous fun m => (⟨f m, w m⟩ : TotalSpace F E)) :
    Continuous fun m => b.form (f m) (v m) (w m) :=
  b.continuous.comp (continuous_fiberProd_mk hv hw)

/-- The continuity condition in the concrete form of the definition: on the subspace
`{(v, w) ∈ E × E : p(v) = p(w)}` of `E × E` the map `(v, w) ↦ b_{p(v)}(v, w)` is continuous. -/
theorem continuous_form_subtype (b : InnerProduct F E) :
    Continuous fun p : {p : TotalSpace F E × TotalSpace F E // p.1.proj = p.2.proj} =>
      b.form p.1.1.proj p.1.1.snd (cast (congrArg E p.2.symm) p.1.2.snd) := by
  have hg : Continuous fun p : {p : TotalSpace F E × TotalSpace F E // p.1.proj = p.2.proj} =>
      (⟨p.1.1.proj, (p.1.1.snd, cast (congrArg E p.2.symm) p.1.2.snd)⟩ :
        TotalSpace (F × F) (fun x => E x × E x)) := by
    refine (FiberBundle.Prod.isInducing_diag F E F E).continuous_iff.2 ?_
    refine continuous_subtype_val.congr ?_
    rintro ⟨⟨⟨x, v⟩, ⟨y, w⟩⟩, h⟩
    cases h
    rfl
  exact b.continuous.comp hg

/-- Conversely, a family of symmetric positive definite forms for which the map
`(v, w) ↦ b_{p(v)}(v, w)` is continuous on `{(v, w) ∈ E × E : p(v) = p(w)}` is an inner
product on the bundle. -/
def ofSubtype (form : ∀ x, LinearMap.BilinForm ℝ (E x))
    (symm : ∀ x (v w : E x), form x v w = form x w v)
    (pos : ∀ x (v : E x), v ≠ 0 → 0 < form x v v)
    (h : Continuous fun p : {p : TotalSpace F E × TotalSpace F E // p.1.proj = p.2.proj} =>
      form p.1.1.proj p.1.1.snd (cast (congrArg E p.2.symm) p.1.2.snd)) :
    InnerProduct F E where
  form := form
  symm := symm
  pos := pos
  continuous := (h.comp (((FiberBundle.Prod.isInducing_diag F E F E).continuous).subtype_mk
    fun _ => rfl)).congr fun _ => rfl

/-- The family of forms of `ofSubtype` is the given one. -/
theorem ofSubtype_form (form : ∀ x, LinearMap.BilinForm ℝ (E x))
    (symm : ∀ x (v w : E x), form x v w = form x w v)
    (pos : ∀ x (v : E x), v ≠ 0 → 0 < form x v v)
    (h : Continuous fun p : {p : TotalSpace F E × TotalSpace F E // p.1.proj = p.2.proj} =>
      form p.1.1.proj p.1.1.snd (cast (congrArg E p.2.symm) p.1.2.snd)) :
    (ofSubtype form symm pos h).form = form :=
  rfl

/-- The product of an inner product with a continuous positive function on the base is an
inner product, when the projection of the bundle is continuous. -/
def smul (b : InnerProduct F E) (hp : Continuous (TotalSpace.proj : TotalSpace F E → B))
    (f : B → ℝ) (hf : Continuous f) (hpos : ∀ x, 0 < f x) : InnerProduct F E where
  form x := f x • b.form x
  symm x v w := by simp [b.symm x v w]
  pos x v hv := mul_pos (hpos x) (b.pos x v hv)
  continuous := (hf.comp (hp.comp (continuous_fiberProd_fst F E))).mul b.continuous

/-- The sum of two inner products is an inner product. -/
def add (b b' : InnerProduct F E) : InnerProduct F E where
  form x := b.form x + b'.form x
  symm x v w := by simp [b.symm x v w, b'.symm x v w]
  pos x v hv := add_pos (b.pos x v hv) (b'.pos x v hv)
  continuous := b.continuous.add b'.continuous

end General

/-! ### Riemannian bundles and trivial bundles -/

section VectorBundle

/-- A vector bundle in the sense of Mathlib whose model fibre is finite-dimensional has
finite-dimensional fibres: it is a family to which the definition applies. -/
theorem finiteDimensional_fiber {B : Type*} [TopologicalSpace B] (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (E : B → Type*)
    [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E] (x : B) :
    FiniteDimensional ℝ (E x) :=
  ((trivializationAt F E x).continuousLinearEquivAt ℝ x
    (FiberBundle.mem_baseSet_trivializationAt F E x)).symm.toLinearEquiv.finiteDimensional

end VectorBundle

section Riemannian

variable {B : Type*} [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type*) [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [∀ x, FiniteDimensional ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E] [IsContinuousRiemannianBundle F E]

/-- A continuous Riemannian bundle in the sense of Mathlib carries the inner product formed by
the inner products of its fibres. -/
def ofRiemannianBundle : InnerProduct F E where
  form x := innerₗ (E x)
  symm _ v w := real_inner_comm w v
  pos _ _ hv := real_inner_self_pos.2 hv
  continuous := Continuous.inner_bundle (continuous_fiberProd_fst F E)
    (continuous_fiberProd_snd F E)

/-- The forms of `ofRiemannianBundle` are the inner products of the fibres. -/
theorem ofRiemannianBundle_form (x : B) (v w : E x) :
    (ofRiemannianBundle F E).form x v w = inner ℝ v w :=
  rfl

end Riemannian

section Trivial

variable (B : Type*) [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The constant inner product on the trivial bundle with fibre an inner product space. -/
def trivial : InnerProduct F (Bundle.Trivial B F) :=
  ofRiemannianBundle F (Bundle.Trivial B F)

/-- The forms of the constant inner product are the inner product of the fibre. -/
theorem trivial_form (x : B) (v w : F) : (trivial B F).form x v w = inner ℝ v w :=
  rfl

end Trivial

/-! ### A varying inner product on the trivial line bundle over the real line -/

/-- The inner product `b_x(v, w) = (1 + x²) v w` on the trivial line bundle over `ℝ`. -/
def realLine : InnerProduct ℝ (Bundle.Trivial ℝ ℝ) :=
  (trivial ℝ ℝ).smul (FiberBundle.continuous_proj ℝ (Bundle.Trivial ℝ ℝ))
    (fun x => 1 + x ^ 2) (by fun_prop) fun x => by positivity

/-- The forms of `realLine`. -/
theorem realLine_form (x v w : ℝ) : realLine.form x v w = (1 + x ^ 2) * (v * w) := by
  simp [realLine, smul, trivial_form, mul_comm]

/-- The value `b_2(1, 1) = 5`. -/
theorem realLine_form_two : realLine.form 2 1 1 = 5 := by
  rw [realLine_form]
  norm_num

/-- No inner product on a bundle with a nonzero fibre has the zero form on that fibre. -/
theorem form_ne_zero {B : Type*} [TopologicalSpace B] {F : Type*} {E : B → Type*}
    [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, FiniteDimensional ℝ (E x)] (b : InnerProduct F E) (x : B) [Nontrivial (E x)] :
    b.form x ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E x)
  intro h
  have := b.pos x v hv
  simp [h] at this

/-- A family of inner products that jumps is not an inner product on the bundle: on the trivial
line bundle over `ℝ`, no inner product has the forms `b_0(v, w) = 2vw` and `b_x(v, w) = vw` for
`x ≠ 0`, although each of these is an inner product on the fibre. -/
theorem not_exists_form_eq_ite :
    ¬ ∃ b : InnerProduct ℝ (Bundle.Trivial ℝ ℝ), ∀ x v w : ℝ,
      b.form x v w = (if x = 0 then 2 else 1) * (v * w) := by
  rintro ⟨b, hb⟩
  have hc : Continuous fun x : ℝ => b.form x (1 : ℝ) (1 : ℝ) :=
    b.continuous_form_comp (f := id) (v := fun _ => (1 : ℝ)) (w := fun _ => (1 : ℝ))
      (Bundle.Trivial.continuous_totalSpace_mk ℝ ℝ continuous_id continuous_const)
      (Bundle.Trivial.continuous_totalSpace_mk ℝ ℝ continuous_id continuous_const)
  simp only [hb, mul_one] at hc
  have hopen : IsOpen ((fun x : ℝ => if x = 0 then (2 : ℝ) else 1) ⁻¹' Set.Ioi (3 / 2)) :=
    isOpen_Ioi.preimage hc
  have hset : (fun x : ℝ => if x = 0 then (2 : ℝ) else 1) ⁻¹' Set.Ioi (3 / 2) = {0} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_singleton_iff]
    by_cases hx : x = 0
    · simp [hx]; norm_num
    · simp [hx]; norm_num
  rw [hset] at hopen
  exact not_isOpen_singleton (0 : ℝ) hopen

/-! ### A bundle whose rank is not constant -/

section TwoRank

/-- The fibres of a bundle over the two-point space `Bool`: the real line over `true` and the
zero space over `false`. -/
def TwoRankFiber : Bool → Type
  | true => ℝ
  | false => PUnit

/-- Each fibre of the bundle over two points is an abelian group. -/
@[reducible]
def twoRankAddCommGroup : ∀ b, AddCommGroup (TwoRankFiber b)
  | true => inferInstanceAs (AddCommGroup ℝ)
  | false => inferInstanceAs (AddCommGroup PUnit)

attribute [local instance] twoRankAddCommGroup

/-- Each fibre of the bundle over two points is a real vector space. -/
@[reducible]
def twoRankModule : ∀ b, Module ℝ (TwoRankFiber b)
  | true => inferInstanceAs (Module ℝ ℝ)
  | false => inferInstanceAs (Module ℝ PUnit)

attribute [local instance] twoRankModule

/-- Each fibre of the bundle over two points is finite-dimensional. -/
theorem twoRank_finiteDimensional : ∀ b, FiniteDimensional ℝ (TwoRankFiber b)
  | true => inferInstanceAs (FiniteDimensional ℝ ℝ)
  | false => inferInstanceAs (FiniteDimensional ℝ PUnit)

attribute [local instance] twoRank_finiteDimensional

/-- The coordinate of a point of the total space: the vector itself over `true`, and `0` over
`false`. -/
def twoRankCoord : TotalSpace ℝ TwoRankFiber → ℝ
  | ⟨true, v⟩ => v
  | ⟨false, _⟩ => 0

/-- The topology of the total space of the bundle over two points: the real line and a point,
side by side. -/
@[reducible]
def twoRankTopology : TopologicalSpace (TotalSpace ℝ TwoRankFiber) :=
  TopologicalSpace.induced (fun p => (p.proj, twoRankCoord p)) inferInstance

attribute [local instance] twoRankTopology

/-- The coordinate on the total space of the bundle over two points is continuous. -/
theorem continuous_twoRankCoord : Continuous twoRankCoord :=
  continuous_snd.comp
    (continuous_induced_dom (f := fun p : TotalSpace ℝ TwoRankFiber => (p.proj, twoRankCoord p)))

/-- The fibre over `true` sits in the total space of the bundle over two points as the real
line with its usual topology. -/
theorem isEmbedding_twoRank_true :
    Topology.IsEmbedding fun v : ℝ => (⟨true, v⟩ : TotalSpace ℝ TwoRankFiber) := by
  have hg : Topology.IsInducing fun p : TotalSpace ℝ TwoRankFiber => (p.proj, twoRankCoord p) :=
    ⟨rfl⟩
  refine ⟨hg.of_comp_iff.1 ?_, fun v w h => congrArg twoRankCoord h⟩
  exact (isEmbedding_prodMkRight true).isInducing

/-- The product of the coordinates on the line over `true`, together with the zero form over
`false`, is an inner product on a bundle whose rank is not constant. -/
def twoRank : InnerProduct ℝ TwoRankFiber where
  form
    | true => LinearMap.mul ℝ ℝ
    | false => 0
  symm
    | true => fun v w => mul_comm (show ℝ from v) w
    | false => fun _ _ => rfl
  pos
    | true => fun v hv => mul_self_pos.2 hv
    | false => fun v hv => absurd (Subsingleton.elim (α := PUnit) v 0) hv
  continuous := by
    have hc : Continuous fun p : TotalSpace (ℝ × ℝ) (fun x => TwoRankFiber x × TwoRankFiber x) =>
        twoRankCoord ⟨p.proj, p.snd.1⟩ * twoRankCoord ⟨p.proj, p.snd.2⟩ :=
      (continuous_twoRankCoord.comp (continuous_fiberProd_fst ℝ TwoRankFiber)).mul
        (continuous_twoRankCoord.comp (continuous_fiberProd_snd ℝ TwoRankFiber))
    refine hc.congr ?_
    rintro ⟨_ | _, v, w⟩
    · exact (mul_zero (0 : ℝ)).trans rfl
    · rfl

/-- On the line over `true` the inner product of the bundle over two points is the product. -/
theorem twoRank_form_true (v w : ℝ) : twoRank.form true v w = v * w :=
  rfl

/-- The bundle over two points has rank `1` over `true` and rank `0` over `false`. -/
theorem finrank_twoRankFiber :
    Module.finrank ℝ (TwoRankFiber true) = 1 ∧ Module.finrank ℝ (TwoRankFiber false) = 0 :=
  ⟨Module.finrank_self ℝ, Module.finrank_zero_of_subsingleton (M := PUnit)⟩

end TwoRank

end

end VectorBundle.InnerProduct
