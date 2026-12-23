import Canon.AlgebraicTopology.TQFT.OpenClosed.NonCompact
import Canon.AlgebraicTopology.TQFT.OpenClosed.NonCompact.Sanity
import Canon.RingTheory.Frobenius.Basic
import Mathlib.Algebra.DualNumber
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Multilinear.TensorProduct
import Mathlib.RingTheory.AdjoinRoot

open CategoryTheory Limits Manifold ClosedOrientedManifold TrivSqZeroExt
open scoped Manifold ContDiff

noncomputable section

universe u

namespace QT.Witnesses.AlgebraicTopology.TQFT.OpenClosed.NonCompact

section Hochschild

/-! The Hochschild complex of an ungraded algebra. `CobarComplex` and `ChasSullivanComplex` are now
defined for dg algebras and dg modules, so the ungraded notion that the models below use is stated
here. -/

variable {k : Type u} [CommRing k] {A : Type u} [Ring A] [Algebra k A]
  {M : Type u} [AddCommGroup M] [Module k M]

/-- The coboundary of an `n`-cochain `f : Aⁿ → M` for left and right actions `l`, `r`:
`(δf)(a₀, …, aₙ) = a₀ f(a₁, …) + ∑ᵢ (-1)^{i+1} f(…, aᵢaᵢ₊₁, …) + (-1)^{n+1} f(a₀, …, aₙ₋₁) aₙ`. -/
def hochschildCoboundary (l r : A → M → M) {n : ℕ} (f : (Fin n → A) → M)
    (a : Fin (n + 1) → A) : M :=
  l (a 0) (f (Fin.tail a)) +
    ∑ i : Fin n, (-1 : ℤ) ^ (i.val + 1) • f (Fin.contractNth i.castSucc (· * ·) a) +
    (-1 : ℤ) ^ (n + 1) • r (a (Fin.last n)) (f (Fin.init a))

/-- The Hochschild cochain complex `C^•(A; M)` with coefficients in `(M, l, r)`: a cochain complex
of `k`-modules, zero in negative degrees, whose degree-`n` term is the `k`-multilinear maps
`Aⁿ → M` and whose differential is `hochschildCoboundary l r`. -/
structure HochschildCochainComplex (l r : A → M → M) where
  /-- The cochain complex. -/
  complex : CochainComplex (ModuleCat.{u} k) ℤ
  isZero_X_of_neg : ∀ n : ℤ, n < 0 → IsZero (complex.X n)
  /-- The degree-`n` term is the `n`-cochains. -/
  iso : ∀ n : ℕ, complex.X n ≅ ModuleCat.of k (MultilinearMap k (fun _ : Fin n => A) M)
  d_apply : ∀ (n : ℕ) (f : MultilinearMap k (fun _ : Fin n => A) M) (a : Fin (n + 1) → A),
    (iso (n + 1)).hom.hom ((complex.d n ((n + 1 : ℕ) : ℤ)).hom ((iso n).inv.hom f)) a =
      hochschildCoboundary l r f a

end Hochschild

section UngradedCobar

/-! The cobar complex, Yoneda composition and the category `B̂` of an ungraded algebra and ungraded
modules, which the models below use. -/

/-- The cobar complex `B_A(B; C)`: the Hochschild complex of `A` with coefficients `Hom_k(B, C)`. -/
abbrev CobarComplex (k A B C : Type u) [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup B] [Module k B] [Module A B] [SMulCommClass A k B]
    [AddCommGroup C] [Module k C] [Module A C] [SMulCommClass A k C] :=
  HochschildCochainComplex (k := k) (A := A) (M := B →ₗ[k] C)
    (fun a φ => DistribSMul.toLinearMap k C a ∘ₗ φ)
    (fun a φ => φ ∘ₗ DistribSMul.toLinearMap k B a)

variable {k : Type u} [CommRing k]

/-- The elements of degree `n` of the direct sum `⊕ₙ Xₙ`. -/
abbrev totalDeg (X : ℤ → ModuleCat.{u} k) (n : ℤ) : Submodule k (DirectSum ℤ fun n => X n) :=
  LinearMap.range (DirectSum.lof k ℤ (fun n => X n) n)

/-- The direct sum `⊕ₙ Xₙ` is the internal direct sum of its homogeneous parts. -/
theorem isInternal_totalDeg (X : ℤ → ModuleCat.{u} k) : DirectSum.IsInternal (totalDeg X) := by
  let ψ : (DirectSum ℤ fun n => X n) →+ DirectSum ℤ fun n => ↥(totalDeg X n) :=
    DirectSum.toAddMonoid fun n => (DirectSum.of (fun n => ↥(totalDeg X n)) n).comp
      (DirectSum.lof k ℤ (fun n => X n) n).rangeRestrict.toAddMonoidHom
  have hψ : ∀ (n : ℤ) (x : X n), ψ (DirectSum.of (fun n => X n) n x) =
      DirectSum.of (fun n => ↥(totalDeg X n)) n
        ((DirectSum.lof k ℤ (fun n => X n) n).rangeRestrict x) :=
    fun n x => DirectSum.toAddMonoid_of ..
  have hc : ∀ (n : ℤ) (y : ↥(totalDeg X n)), DirectSum.coeAddMonoidHom (totalDeg X)
      (DirectSum.of (fun n => ↥(totalDeg X n)) n y) = y :=
    fun n y => DirectSum.coeAddMonoidHom_of ..
  have h₁ : ψ.comp (DirectSum.coeAddMonoidHom (totalDeg X)) = AddMonoidHom.id _ :=
    DirectSum.addHom_ext fun n y => by
      obtain ⟨_, x, rfl⟩ := y
      exact (congrArg ψ (hc n _)).trans (hψ n x)
  have h₂ : (DirectSum.coeAddMonoidHom (totalDeg X)).comp ψ = AddMonoidHom.id _ :=
    DirectSum.addHom_ext fun n x =>
      (congrArg (DirectSum.coeAddMonoidHom (totalDeg X)) (hψ n x)).trans (hc n _)
  exact ⟨Function.LeftInverse.injective (g := ψ) (DFunLike.congr_fun h₁),
    fun x => ⟨ψ x, DFunLike.congr_fun h₂ x⟩⟩

/-- Yoneda composition `(g ∘ f)(a₁, …, a_{q+p}) = g(a₁, …, a_q) ∘ f(a_{q+1}, …, a_{q+p})`. -/
def yonedaComp {A : Type u} [Ring A] [Algebra k A] {B C D : Type u} [AddCommGroup B] [Module k B]
    [AddCommGroup C] [Module k C] [AddCommGroup D] [Module k D] {p q : ℕ}
    (f : MultilinearMap k (fun _ : Fin p => A) (B →ₗ[k] C))
    (g : MultilinearMap k (fun _ : Fin q => A) (C →ₗ[k] D)) :
    MultilinearMap k (fun _ : Fin (q + p) => A) (B →ₗ[k] D) :=
  ((TensorProduct.lift (LinearMap.mk₂ k (fun (v : C →ₗ[k] D) (u : B →ₗ[k] C) => v ∘ₗ u)
    (fun v v' u => by ext x; simp) (fun c v u => by ext x; simp)
    (fun v u u' => by ext x; simp) (fun c v u => by ext x; simp))).compMultilinearMap
      (g.domCoprod f)).domDomCongr finSumFinEquiv

theorem yonedaComp_apply {A : Type u} [Ring A] [Algebra k A] {B C D : Type u} [AddCommGroup B]
    [Module k B] [AddCommGroup C] [Module k C] [AddCommGroup D] [Module k D] {p q : ℕ}
    (f : MultilinearMap k (fun _ : Fin p => A) (B →ₗ[k] C))
    (g : MultilinearMap k (fun _ : Fin q => A) (C →ₗ[k] D)) (a : Fin (q + p) → A) :
    yonedaComp f g a =
      g (fun i => a (Fin.castAdd p i)) ∘ₗ f (fun j => a (Fin.natAdd q j)) := by
  first
  | rfl
  | simp [yonedaComp]

open GradedLinearQuiver

variable {A : Type u} [Ring A] [Algebra k A] {ι : Type u} {B : ι → Type u}
  [∀ Y, AddCommGroup (B Y)] [∀ Y, Module k (B Y)] [∀ Y, Module A (B Y)]
  [∀ Y, SMulCommClass A k (B Y)]

/-- The graded quiver with the morphisms `⊕ₙ B_A(B Y; B Z)ⁿ`. -/
def cobarQuiver (cobar : ∀ Y Z, CobarComplex k A (B Y) (B Z)) : GradedLinearQuiver.{u, u} k := by
  first
  | exact ⟨ι, fun Y Z => DirectSum ℤ fun n => (cobar Y Z).complex.X n,
      fun Y Z => totalDeg (cobar Y Z).complex.X,
      fun Y Z => isInternal_totalDeg (cobar Y Z).complex.X⟩
  | exact ⟨ι, fun Y Z => DirectSum ℤ fun n => (cobar Y Z).complex.X n,
      fun _ _ => inferInstance, fun _ _ => inferInstance,
      fun Y Z => totalDeg (cobar Y Z).complex.X,
      fun Y Z => isInternal_totalDeg (cobar Y Z).complex.X⟩
  | exact ⟨ι, fun Y Z => DirectSum ℤ fun n => (cobar Y Z).complex.X n,
      fun _ _ => inferInstance, fun _ _ => inferInstance,
      fun Y Z => totalDeg (cobar Y Z).complex.X⟩
  | exact
      { Obj := ι
        Hom := fun Y Z => DirectSum ℤ fun n => (cobar Y Z).complex.X n
        homDeg := fun Y Z => totalDeg (cobar Y Z).complex.X }

/-- The object of `cobarQuiver` of an index. -/
def cobarObj (cobar : ∀ Y Z, CobarComplex k A (B Y) (B Z)) (Y : ι) : (cobarQuiver cobar).Obj := Y

/-- The morphism of an element of degree `n` of the cobar complex. -/
def cobarLof (cobar : ∀ Y Z, CobarComplex k A (B Y) (B Z)) {Y Z : ι} (n : ℤ)
    (x : (cobar Y Z).complex.X n) :
    (cobarQuiver cobar).Hom (cobarObj cobar Y) (cobarObj cobar Z) :=
  DirectSum.lof k ℤ (fun n => (cobar Y Z).complex.X n) n x

/-- The arrow of an element of degree `n` of the cobar complex. -/
def cobarArrow (cobar : ∀ Y Z, CobarComplex k A (B Y) (B Z)) {Y Z : ι}
    (n : ℤ) (x : (cobar Y Z).complex.X n) : cobarObj cobar Y ⟶ cobarObj cobar Z := by
  first
  | exact ⟨n, cobarLof cobar n x,
      LinearMap.mem_range_self (DirectSum.lof k ℤ (fun n => (cobar Y Z).complex.X n) n) x⟩
  | exact ⟨n, (⟨DirectSum.lof k ℤ (fun n => (cobar Y Z).complex.X n) n x,
      LinearMap.mem_range_self (DirectSum.lof k ℤ (fun n => (cobar Y Z).complex.X n) n) x⟩ :
      ↥(totalDeg (cobar Y Z).complex.X n))⟩

variable (A B) in
/-- The category `B̂` of a family of modules: an A∞-category on the cobar complexes with `μ¹` the
cobar differential, `μ²` Yoneda composition up to a sign, and `μ^d = 0` for `d ≥ 3`. -/
structure YonedaAInfinityCategory where
  /-- The cobar complexes. -/
  cobar : ∀ Y Z, CobarComplex k A (B Y) (B Z)
  /-- The A∞-structure. -/
  toAInfinityCategory : AInfinityCategory (cobarQuiver cobar)
  isDG : ∀ {Y Z : (cobarQuiver cobar).Obj} (p : Quiver.Path Y Z), 3 ≤ p.length →
    toAInfinityCategory.μ p = 0
  mu1_eq : ∀ (Y Z : ι) (n : ℤ) (x : (cobar Y Z).complex.X n),
    toAInfinityCategory.μ (Quiver.Path.cons Quiver.Path.nil (cobarArrow cobar n x)) =
      cobarLof cobar (n + 1) (((cobar Y Z).complex.d n (n + 1)).hom x)
  /-- The sign of the product of a `p`-cochain and a `q`-cochain. -/
  ε : ℕ → ℕ → ℤˣ
  mu2_eq : ∀ (Y Z W : ι) (p q : ℕ)
    (f : MultilinearMap k (fun _ : Fin p => A) (B Y →ₗ[k] B Z))
    (g : MultilinearMap k (fun _ : Fin q => A) (B Z →ₗ[k] B W)),
    toAInfinityCategory.μ (Quiver.Path.cons (Quiver.Path.cons Quiver.Path.nil
      (cobarArrow cobar (p : ℤ) (((cobar Y Z).iso p).inv.hom f)))
      (cobarArrow cobar (q : ℤ) (((cobar Z W).iso q).inv.hom g))) =
      (ε p q : ℤ) • cobarLof cobar ((q + p : ℕ) : ℤ)
        (((cobar Y W).iso (q + p)).inv.hom (yonedaComp f g))

end UngradedCobar

/-- The (unique) tangent orientation of an empty manifold. -/
def emptyOrientation {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [IsEmpty M] (m : ℕ) : TangentOrientation I M m where
  toFun x := isEmptyElim x
  exists_frame x := isEmptyElim x

/-- The empty closed oriented `n`-manifold: the monoidal unit of `(Cob(n+1), ⊔, ∅)`. -/
def emptyObj (n : ℕ) : ClosedOrientedManifold.{u} n :=
  letI : TopologicalSpace PEmpty.{u + 1} := ⊥
  letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) PEmpty.{u + 1} := ChartedSpace.empty _ _
  { carrier := PEmpty
    isManifold := IsManifold.empty _
    orientation := emptyOrientation _ _ _ }

instance isEmpty_emptyObj (n : ℕ) : IsEmpty (emptyObj.{u} n).carrier :=
  inferInstanceAs (IsEmpty PEmpty)

/-- The empty `(n+1)`-manifold as a cobordism `∅ → ∅`. -/
def emptyCob (n : ℕ) : Cobordism (emptyObj.{u} n) (emptyObj.{u} n) :=
  letI : TopologicalSpace PEmpty.{u + 1} := ⊥
  letI : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1))
    PEmpty.{u + 1} := ChartedSpace.empty _ _
  { W := PEmpty
    isManifold := IsManifold.empty _
    orientation := emptyOrientation _ _ _
    inclIn := fun y => isEmptyElim y
    inclOut := fun y => isEmptyElim y
    isSmoothEmbedding_inclIn :=
      ⟨⟨ULift ℝ, inferInstance, inferInstance, fun y => isEmptyElim y⟩,
        Topology.IsEmbedding.of_subsingleton _⟩
    isSmoothEmbedding_inclOut :=
      ⟨⟨ULift ℝ, inferInstance, inferInstance, fun y => isEmptyElim y⟩,
        Topology.IsEmbedding.of_subsingleton _⟩
    disjoint_range := by simp
    range_union := by ext x; exact isEmptyElim x
    isBoundaryOrientation_in := by
      unfold TangentOrientation.IsBoundaryOrientation
      intro y; exact isEmptyElim y
    isBoundaryOrientation_out := by
      unfold TangentOrientation.IsBoundaryOrientation
      intro y; exact isEmptyElim y }

instance isEmpty_emptyCob (n : ℕ) : IsEmpty (emptyCob.{u} n).W :=
  inferInstanceAs (IsEmpty PEmpty)

/-- The empty cobordism `∅ → ∅` has positive boundary (vacuously: it has no components). -/
theorem emptyCob_isPositiveBoundary (n : ℕ) : (emptyCob.{u} n).IsPositiveBoundary :=
  Cobordism.isPositiveBoundary_of_isEmpty _

instance : Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
  Module.finrank_zero_iff.mp (by rw [finrank_euclideanSpace, Fintype.card_fin])

/-- The positively oriented point `+`, an object of `Cob(1)` (the closed-string end of the
`1+1`-dimensional theories of Moore–Segal lives in `Cob(2)`, whose objects need `S¹`). -/
def posPoint : ClosedOrientedManifold.{0} 0 where
  carrier := EuclideanSpace ℝ (Fin 0)
  compactSpace := ⟨Set.subsingleton_of_subsingleton.isCompact⟩
  orientation :=
    { toFun := fun _ => positiveOrientation
      exists_frame := fun _ => by
        refine ⟨Set.univ, Filter.univ_mem, fun i => i.elim0, fun i => i.elim0, true,
          fun x _ => ?_⟩
        have : Subsingleton
            (TangentSpace (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 0))) x) :=
          inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
        refine ⟨Module.Basis.empty _, fun i => i.elim0, ?_⟩
        rw [Module.Basis.orientation_isEmpty]
        exact iff_of_true rfl rfl }

/-- The point is nonempty, so it is not the unit `∅`. -/
instance : Nonempty posPoint.carrier := inferInstanceAs (Nonempty (EuclideanSpace ℝ (Fin 0)))

section Point

theorem partialProd_last {M : Type*} [CommMonoid M] {n : ℕ} (f : Fin n → M) :
    Fin.partialProd f (Fin.last n) = ∏ i, f i := by
  simp only [Fin.partialProd, Fin.val_last]
  rw [List.take_of_length_le (by simp), List.prod_ofFn]

theorem prod_contractNth {M : Type*} [CommMonoid M] {n : ℕ} (g : Fin (n + 1) → M)
    (j : Fin n) : ∏ i, Fin.contractNth j.castSucc (· * ·) g i = ∏ i, g i := by
  rw [← partialProd_last, ← partialProd_last, Fin.partialProd_contractNth, Function.comp_apply]
  congr 1
  rw [Fin.succAbove_of_le_castSucc]
  · exact Fin.succ_last n
  · rw [Fin.le_def]; simp

/-- The scalar `1 + Σ_{i<n} (-1)^{i+1} + (-1)^{n+1}` by which the coboundary of the point acts. -/
def pointCoeff (n : ℕ) : ℤ := 1 + ∑ i : Fin n, (-1 : ℤ) ^ (i.val + 1) + (-1) ^ (n + 1)

theorem sum_neg_one_pow (n : ℕ) :
    ∑ i : Fin n, (-1 : ℤ) ^ (i.val + 1) = if Even n then 0 else -1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    rcases Nat.even_or_odd n with h | h
    · have h' : ¬ Even (n + 1) := by simpa [Nat.even_add_one] using h
      simp [h, h', pow_succ, h.neg_one_pow]
    · have h' : Even (n + 1) := by simpa [Nat.even_add_one, Nat.not_even_iff_odd] using h
      have h'' : ¬ Even n := Nat.not_even_iff_odd.2 h
      simp [h', h'', pow_succ, h.neg_one_pow]

theorem pointCoeff_eq (n : ℕ) : pointCoeff n = if Even n then 0 else 1 := by
  rw [pointCoeff, sum_neg_one_pow]
  rcases Nat.even_or_odd n with h | h
  · have : Odd (n + 1) := h.add_one
    simp [h, this.neg_one_pow]
  · have : Even (n + 1) := h.add_one
    simp [Nat.not_even_iff_odd.2 h, this.neg_one_pow]

theorem pointCoeff_mul_succ (n : ℕ) : pointCoeff n * pointCoeff (n + 1) = 0 := by
  rw [pointCoeff_eq, pointCoeff_eq]
  rcases Nat.even_or_odd n with h | h
  · simp [h]
  · simp [h.add_one, Nat.not_even_iff_odd.2 h]

variable (k : Type u) [CommRing k] (M : Type u) [AddCommGroup M] [Module k M]

theorem multilinear_apply_eq {n : ℕ} (f : MultilinearMap k (fun _ : Fin n => k) M)
    (a : Fin n → k) : f a = (∏ i, a i) • f 1 := by
  conv_lhs => rw [← MultilinearMap.mkPiRing_apply_one_eq_self f]
  rfl

/-- The coboundary of the point `A = k`: `f ↦ pointCoeff n • (a ↦ (∏ aᵢ) • f 1)`. -/
def pointDiff (n : ℕ) : MultilinearMap k (fun _ : Fin n => k) M →ₗ[k]
    MultilinearMap k (fun _ : Fin (n + 1) => k) M where
  toFun f := pointCoeff n • MultilinearMap.mkPiRing k (Fin (n + 1)) (f 1)
  map_add' f g := by ext; simp [MultilinearMap.mkPiRing_apply, smul_add]
  map_smul' c f := by ext; simp [MultilinearMap.mkPiRing_apply, smul_comm c]

/-- The terms of the Hochschild complex of the point: `n`-cochains in degree `n ≥ 0`, `0` below. -/
def pointX : ℤ → ModuleCat.{u} k
  | Int.ofNat n => ModuleCat.of k (MultilinearMap k (fun _ : Fin n => k) M)
  | Int.negSucc _ => ModuleCat.of k PUnit

/-- The differential of `pointX`: the coboundary `pointDiff` in degrees `n ≥ 0`. -/
def pointD : ∀ i : ℤ, pointX k M i ⟶ pointX k M (i + 1)
  | Int.ofNat n => ModuleCat.ofHom (pointDiff k M n)
  | Int.negSucc _ => 0

/-- `d² = 0`: `c(n) c(n + 1) = 0`. -/
theorem pointD_comp (i : ℤ) : pointD k M i ≫ pointD k M (i + 1) = 0 := by
  match i with
  | Int.negSucc _ => simp [pointD]
  | Int.ofNat n =>
    change ModuleCat.ofHom (pointDiff k M n) ≫ ModuleCat.ofHom (pointDiff k M (n + 1)) = 0
    ext f
    simp [pointDiff, MultilinearMap.mkPiRing_apply, smul_smul, mul_comm (pointCoeff (n + 1)),
      pointCoeff_mul_succ]

/-- The cochain complex `pointX` with differential `pointD`. -/
def pointComplex : CochainComplex (ModuleCat.{u} k) ℤ :=
  CochainComplex.of (pointX k M) (pointD k M) (pointD_comp k M)

variable {k M} in
theorem pointDiff_apply (l r : k → M → M) (hl : ∀ a m, l a m = a • m)
    (hr : ∀ a m, r a m = a • m) {n : ℕ} (f : MultilinearMap k (fun _ : Fin n => k) M)
    (a : Fin (n + 1) → k) : pointDiff k M n f a = hochschildCoboundary l r f a := by
  have h0 : l (a 0) (f (Fin.tail a)) = (∏ i, a i) • f 1 := by
    rw [hl, multilinear_apply_eq k M f, smul_smul, Fin.prod_univ_succ a]; rfl
  have h1 : ∀ i : Fin n, f (Fin.contractNth i.castSucc (· * ·) a) = (∏ i, a i) • f 1 :=
    fun i => by rw [multilinear_apply_eq k M f, prod_contractNth]
  have h2 : r (a (Fin.last n)) (f (Fin.init a)) = (∏ i, a i) • f 1 := by
    rw [hr, multilinear_apply_eq k M f, smul_smul, Fin.prod_univ_castSucc a, mul_comm]; rfl
  show pointCoeff n • ((∏ i, a i) • f 1) = _
  simp only [hochschildCoboundary, h0, h1, h2]
  rw [pointCoeff, add_smul, add_smul, one_smul, Finset.sum_smul]

variable {k M} in
/-- The Hochschild complex of the point `Ω(pt) = k` with coefficients in a `k`-module `M` whose
two actions are scalar multiplication. -/
def pointHochschild (l r : k → M → M) (hl : ∀ a m, l a m = a • m) (hr : ∀ a m, r a m = a • m) :
    HochschildCochainComplex (k := k) (A := k) (M := M) l r where
  complex := pointComplex k M
  isZero_X_of_neg n hn := by
    match n, hn with
    | Int.negSucc _, _ =>
      change IsZero (ModuleCat.of k PUnit)
      exact ModuleCat.isZero_of_subsingleton _
  iso n := Iso.refl (ModuleCat.of k (MultilinearMap k (fun _ : Fin n => k) M))
  d_apply n f a := by
    have : (pointComplex k M).d (n : ℤ) ((n + 1 : ℕ) : ℤ) = ModuleCat.ofHom (pointDiff k M n) :=
      CochainComplex.of_d _ _ (n : ℤ)
    rw [this]
    exact pointDiff_apply l r hl hr f a

/-- Model of `HochschildCochainComplex`: the cobar complex `B_{Ω(pt)}(Ω(pt); Ω(pt))` of the point
`X = Y = Z = pt`, `Ω(pt) = ℝ` (Moore–Segal §6.2, eqs. 6.8-6.10, at `X = pt`): `n`-cochains
`ℝⁿ → Hom_ℝ(ℝ, ℝ)` in degree `n`, nonzero in every degree `n ≥ 0`, with the cobar
differential; its cohomology is `Ext_ℝ(ℝ, ℝ) = ℝ` in degree `0`. -/
def cobarComplexPoint : HochschildCochainComplex (k := ℝ) (A := ℝ) (M := ℝ →ₗ[ℝ] ℝ)
    (fun a φ => DistribSMul.toLinearMap ℝ ℝ a ∘ₗ φ)
    (fun a φ => φ ∘ₗ DistribSMul.toLinearMap ℝ ℝ a) :=
  pointHochschild _ _ (fun a φ => by ext; simp) (fun a φ => by ext; simpa using φ.map_smul a 1)

end Point

section General

variable {k : Type u} [CommRing k] {A : Type u} [Ring A] [Algebra k A]
  {M : Type u} [AddCommGroup M] [Module k M]

/-- The contraction `(a₀, …, aₙ) ↦ (…, a_c a_{c+1}, …)` at a natural position `c`. -/
def contr {n : ℕ} (c : ℕ) (a : Fin (n + 1) → A) : Fin n → A := fun i =>
  if (i : ℕ) < c then a i.castSucc else if (i : ℕ) = c then a i.castSucc * a i.succ else a i.succ

theorem contr_zero_zero {n : ℕ} (a : Fin (n + 2) → A) : contr 0 a 0 = a 0 * a 1 := by
  simp [contr]

theorem tail_contr_zero {n : ℕ} (a : Fin (n + 2) → A) :
    Fin.tail (contr 0 a) = Fin.tail (Fin.tail a) := by
  funext i; simp [contr, Fin.tail]

theorem contr_zero_of_pos {n j : ℕ} (hj : 0 < j) (a : Fin (n + 2) → A) : contr j a 0 = a 0 := by
  simp [contr, hj]

theorem tail_contr_of_pos {n j : ℕ} (hj : 0 < j) (a : Fin (n + 2) → A) :
    Fin.tail (contr j a) = contr (j - 1) (Fin.tail a) := by
  funext i
  simp only [contr, Fin.tail, Fin.val_succ, Fin.succ_castSucc]
  split_ifs <;> first | omega | rfl

theorem contr_contr {n c d : ℕ} (hcd : c ≤ d) (a : Fin (n + 2) → A) :
    contr c (contr (d + 1) a) = contr d (contr c a) := by
  funext i
  simp only [contr, Fin.val_castSucc, Fin.val_succ, Fin.succ_castSucc]
  split_ifs <;> first | omega | rfl | exact mul_assoc _ _ _ | exact (mul_assoc _ _ _).symm

theorem contr_last_of_lt {n c : ℕ} (hc : c < n) (a : Fin (n + 2) → A) :
    contr c a (Fin.last n) = a (Fin.last (n + 1)) := by
  simp only [contr, Fin.val_last]
  rw [if_neg (by omega), if_neg (by omega)]
  rfl

theorem init_contr_of_lt {n c : ℕ} (hc : c < n) (a : Fin (n + 2) → A) :
    Fin.init (contr c a) = contr c (Fin.init a) := by
  funext i
  simp only [contr, Fin.init, Fin.val_castSucc, Fin.succ_castSucc] <;>
    split_ifs <;> first | omega | rfl

theorem contr_last_self {n : ℕ} (a : Fin (n + 2) → A) :
    contr n a (Fin.last n) = a (Fin.last n).castSucc * a (Fin.last (n + 1)) := by
  simp only [contr, Fin.val_last, lt_irrefl, if_false, if_true]
  rfl

theorem init_contr_self {n : ℕ} (a : Fin (n + 2) → A) :
    Fin.init (contr n a) = Fin.init (Fin.init a) := by
  funext i
  simp only [contr, Fin.init, Fin.val_castSucc, i.isLt, if_true]

variable (l r : A →ₗ[k] M →ₗ[k] M)

/-- The `j`-th coface `Aⁿ → M` to `Aⁿ⁺¹ → M` of the Hochschild complex. -/
def face (n j : ℕ) (f : (Fin n → A) → M) (a : Fin (n + 1) → A) : M :=
  if j = 0 then l (a 0) (f (Fin.tail a))
  else if j = n + 1 then r (a (Fin.last n)) (f (Fin.init a)) else f (contr (j - 1) a)

theorem hochschildCoboundary_eq (n : ℕ) (f : (Fin n → A) → M) (a : Fin (n + 1) → A) :
    hochschildCoboundary (fun a m => l a m) (fun a m => r a m) f a =
      ∑ j ∈ Finset.range (n + 2), (-1 : ℤ) ^ j • face l r n j f a := by
  have hmid : ∑ i : Fin n, (-1 : ℤ) ^ (i.val + 1) • f (Fin.contractNth i.castSucc (· * ·) a) =
      ∑ j ∈ Finset.range n, (-1 : ℤ) ^ (j + 1) • face l r n (j + 1) f a := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => (-1 : ℤ) ^ (j + 1) • face l r n (j + 1) f a)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (i : ℕ) + 1 ≠ n + 1 := by omega
    simp only [face, Nat.add_one_ne_zero, if_false, h1, Nat.add_sub_cancel]
    rfl
  rw [hochschildCoboundary, hmid, Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [face, ↓reduceIte, pow_zero, one_smul, Nat.add_one_ne_zero]
  abel

/-- The laws of an `A`-bimodule `(M, l, r)`. -/
structure IsBimodule : Prop where
  left_mul : ∀ a b m, l (a * b) m = l a (l b m)
  right_mul : ∀ a b m, r (a * b) m = r b (r a m)
  left_right : ∀ a b m, l a (r b m) = r b (l a m)

variable {l r}

theorem face_face (h : IsBimodule l r) {n i j : ℕ} (hij : i ≤ j) (hj : j ≤ n + 1)
    (f : (Fin n → A) → M) (a : Fin (n + 2) → A) :
    face l r (n + 1) (j + 1) (face l r n i f) a = face l r (n + 1) i (face l r n j f) a := by
  obtain rfl | ⟨hi0, hin⟩ | rfl : i = 0 ∨ (0 < i ∧ i ≤ n) ∨ i = n + 1 := by omega
  · obtain rfl | ⟨hj0, hjn⟩ | rfl : j = 0 ∨ (0 < j ∧ j ≤ n) ∨ j = n + 1 := by omega
    · have h1 : (0 + 1 : ℕ) ≠ n + 1 + 1 := by omega
      simp only [face, ↓reduceIte, Nat.add_one_ne_zero, h1, Nat.add_sub_cancel,
        contr_zero_zero, tail_contr_zero, h.left_mul, Nat.zero_ne_add_one, Fin.tail,
        Fin.succ_zero_eq_one]
    · have h1 : j + 1 ≠ n + 1 + 1 := by omega
      have h2 : j ≠ 0 := by omega
      have h3 : j ≠ n + 1 := by omega
      simp only [face, ↓reduceIte, Nat.add_one_ne_zero, h1, h2, h3, Nat.add_sub_cancel,
        contr_zero_of_pos hj0, tail_contr_of_pos hj0, Nat.zero_ne_add_one]
    · simp only [face, ↓reduceIte, Nat.add_one_ne_zero, h.left_right, Nat.add_sub_cancel,
        Fin.tail_init_eq_init_tail, Nat.zero_ne_add_one, Fin.init, Fin.tail, Fin.castSucc_zero,
        Fin.succ_last]
  · have hi1 : i ≠ 0 := by omega
    have hi2 : i ≠ n + 1 + 1 := by omega
    have hi3 : i ≠ n + 1 := by omega
    obtain ⟨hj0, hjn⟩ | rfl : (0 < j ∧ j ≤ n) ∨ j = n + 1 := by omega
    · have h1 : j + 1 ≠ n + 1 + 1 := by omega
      have h2 : j ≠ 0 := by omega
      have h3 : j ≠ n + 1 := by omega
      simp only [face, ↓reduceIte, Nat.add_one_ne_zero, h1, h2, h3, hi1, hi2, hi3,
        Nat.add_sub_cancel]
      rw [show j = (j - 1) + 1 by omega, contr_contr (by omega), Nat.add_sub_cancel]
    · simp only [face, ↓reduceIte, Nat.add_one_ne_zero, hi1, hi2, hi3,
        Nat.add_sub_cancel, contr_last_of_lt (show i - 1 < n by omega),
        init_contr_of_lt (show i - 1 < n by omega)]
  · obtain rfl : j = n + 1 := by omega
    have h1 : n + 1 ≠ n + 1 + 1 := by omega
    simp only [face, ↓reduceIte, Nat.add_one_ne_zero, h1, Nat.add_sub_cancel,
      contr_last_self, init_contr_self, h.right_mul, Fin.init]

theorem face_sum (m j : ℕ) (s : Finset ℕ) (z : ℕ → ℤ) (g : ℕ → (Fin m → A) → M)
    (a : Fin (m + 1) → A) :
    face l r m j (fun b => ∑ i ∈ s, z i • g i b) a = ∑ i ∈ s, z i • face l r m j (g i) a := by
  simp only [face]
  split_ifs <;> simp [map_sum, map_zsmul]

/-- `d² = 0` on functions. -/
theorem sum_face_sum_face (h : IsBimodule l r) (n : ℕ) (f : (Fin n → A) → M)
    (a : Fin (n + 2) → A) :
    ∑ J ∈ Finset.range (n + 3), (-1 : ℤ) ^ J • face l r (n + 1) J
      (fun b => ∑ I ∈ Finset.range (n + 2), (-1 : ℤ) ^ I • face l r n I f b) a = 0 := by
  set F : ℕ → ℕ → M := fun x y => face l r (n + 1) x (face l r n y f) a
  simp only [face_sum, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hsplit : ∀ I ∈ Finset.range (n + 2),
      ∑ J ∈ Finset.range (n + 3), ((-1 : ℤ) ^ J * (-1) ^ I) • F J I =
        ∑ J ∈ Finset.range (I + 1), ((-1 : ℤ) ^ (J + I)) • F J I -
          ∑ j ∈ Finset.Ico I (n + 2), ((-1 : ℤ) ^ (I + j)) • F I j := by
    intro I hI
    rw [Finset.mem_range] at hI
    rw [← Finset.sum_range_add_sum_Ico _ (show I + 1 ≤ n + 3 by omega), sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun J _ => by rw [pow_add]
    · rw [show n + 3 = n + 2 + 1 by rfl, ← Finset.sum_Ico_add']
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Ico] at hj
      simp only [F]
      rw [face_face h hj.1 (by omega), ← neg_smul]
      congr 1
      rw [pow_add, pow_succ]
      ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, sub_eq_zero]
  exact Finset.sum_comm' fun y x => by
    simp only [Finset.mem_range, Finset.mem_Ico]; omega

end General

section Multilinear

variable {k : Type u} [CommRing k] {A : Type u} [Ring A] [Algebra k A]
  {M : Type u} [AddCommGroup M] [Module k M]

theorem exists_contr_update {n c : ℕ} (hc : c < n) (a : Fin (n + 1) → A) (i : Fin (n + 1)) :
    ∃ (i' : Fin n) (φ : A →ₗ[k] A), ∀ x, contr c (Function.update a i x) =
      Function.update (contr c a) i' (φ x) := by
  obtain hi | rfl | hi | hi : (i : ℕ) < c ∨ (i : ℕ) = c ∨ (i : ℕ) = c + 1 ∨ c + 1 < i := by omega
  · refine ⟨⟨i, by omega⟩, LinearMap.id, fun x => funext fun m => ?_⟩
    simp only [contr, Function.update_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ,
      LinearMap.id_apply]
    split_ifs <;> first | omega | rfl
  · refine ⟨⟨i, hc⟩, LinearMap.mulRight k (a ⟨i + 1, by omega⟩), fun x => funext fun m => ?_⟩
    simp only [contr, Function.update_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ,
      LinearMap.mulRight_apply]
    split_ifs <;> first | omega | rfl | (congr 2; ext; simp only [Fin.val_succ]; omega)
  · refine ⟨⟨c, hc⟩, LinearMap.mulLeft k (a ⟨c, by omega⟩), fun x => funext fun m => ?_⟩
    simp only [contr, Function.update_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ,
      LinearMap.mulLeft_apply]
    split_ifs <;> first | omega | rfl | (congr 2; ext; simp only [Fin.val_castSucc]; omega)
  · refine ⟨⟨i - 1, by omega⟩, LinearMap.id, fun x => funext fun m => ?_⟩
    simp only [contr, Function.update_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ,
      LinearMap.id_apply]
    split_ifs <;> first | omega | rfl

/-- The contraction coface `f ↦ f(…, a_c a_{c+1}, …)` on multilinear cochains. -/
def contrFace {n : ℕ} (c : Fin n) :
    MultilinearMap k (fun _ : Fin n => A) M →ₗ[k]
      MultilinearMap k (fun _ : Fin (n + 1) => A) M where
  toFun f := MultilinearMap.mk' (fun a => f (contr c a))
    (fun a i x y => by
      obtain ⟨i', φ, hφ⟩ := exists_contr_update (k := k) c.isLt a i
      rw [hφ, hφ, hφ, map_add, f.map_update_add])
    (fun a i t x => by
      obtain ⟨i', φ, hφ⟩ := exists_contr_update (k := k) c.isLt a i
      rw [hφ, hφ, map_smul, f.map_update_smul])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (l r : A →ₗ[k] M →ₗ[k] M)

/-- The left coface `f ↦ a₀ f(a₁, …)`. -/
def leftFace {n : ℕ} :
    MultilinearMap k (fun _ : Fin n => A) M →ₗ[k]
      MultilinearMap k (fun _ : Fin (n + 1) => A) M where
  toFun f := LinearMap.uncurryLeft (M := fun _ : Fin (n + 1) => A)
    { toFun := fun a => (l a).compMultilinearMap f
      map_add' := fun a b => by ext; simp
      map_smul' := fun c a => by ext; simp }
  map_add' f g := by ext; simp [LinearMap.uncurryLeft_apply]
  map_smul' c f := by ext; simp [LinearMap.uncurryLeft_apply]

/-- The right coface `f ↦ f(…, aₙ₋₁) aₙ`. -/
def rightFace {n : ℕ} :
    MultilinearMap k (fun _ : Fin n => A) M →ₗ[k]
      MultilinearMap k (fun _ : Fin (n + 1) => A) M where
  toFun f := MultilinearMap.uncurryRight (M := fun _ : Fin (n + 1) => A)
    (r.flip.compMultilinearMap f)
  map_add' f g := by ext; simp [MultilinearMap.uncurryRight_apply]
  map_smul' c f := by ext; simp [MultilinearMap.uncurryRight_apply]

/-- The Hochschild coboundary on `k`-multilinear cochains. -/
def hochschildMap (n : ℕ) :
    MultilinearMap k (fun _ : Fin n => A) M →ₗ[k] MultilinearMap k (fun _ : Fin (n + 1) => A) M :=
  leftFace l + ∑ i : Fin n, (-1 : ℤ) ^ (i.val + 1) • contrFace i +
    (-1 : ℤ) ^ (n + 1) • rightFace r

theorem hochschildMap_apply (n : ℕ) (f : MultilinearMap k (fun _ : Fin n => A) M)
    (a : Fin (n + 1) → A) :
    hochschildMap l r n f a = hochschildCoboundary (fun a m => l a m) (fun a m => r a m) f a := by
  simp only [hochschildMap, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    MultilinearMap.add_apply, MultilinearMap.smul_apply, MultilinearMap.sum_apply]
  rfl

variable {l r}

theorem hochschildMap_hochschildMap (h : IsBimodule l r) (n : ℕ)
    (f : MultilinearMap k (fun _ : Fin n => A) M) :
    hochschildMap l r (n + 1) (hochschildMap l r n f) = 0 := by
  ext a
  have hf : ⇑(hochschildMap l r n f) = fun b =>
      ∑ I ∈ Finset.range (n + 2), (-1 : ℤ) ^ I • face l r n I f b :=
    funext fun b => (hochschildMap_apply l r n f b).trans (hochschildCoboundary_eq l r n f b)
  rw [hochschildMap_apply, hochschildCoboundary_eq, hf]
  exact sum_face_sum_face h n f a

variable (l r)

/-- The terms: `n`-cochains in degree `n ≥ 0`, `0` below. -/
def hochX : ℤ → ModuleCat.{u} k
  | Int.ofNat n => ModuleCat.of k (MultilinearMap k (fun _ : Fin n => A) M)
  | Int.negSucc _ => ModuleCat.of k PUnit

/-- The differential: `hochschildMap` in degrees `n ≥ 0`. -/
def hochD : ∀ i : ℤ, hochX (k := k) (A := A) (M := M) i ⟶ hochX (k := k) (A := A) (M := M) (i + 1)
  | Int.ofNat n => ModuleCat.ofHom (hochschildMap l r n)
  | Int.negSucc _ => 0

variable {l r}

theorem hochD_comp (h : IsBimodule l r) (i : ℤ) : hochD l r i ≫ hochD l r (i + 1) = 0 := by
  match i with
  | Int.negSucc _ => simp [hochD]
  | Int.ofNat n =>
    refine ModuleCat.hom_ext (LinearMap.ext fun f => ?_)
    exact hochschildMap_hochschildMap h n f

/-- The Hochschild cochain complex of a bimodule. -/
def hochComplex (h : IsBimodule l r) : CochainComplex (ModuleCat.{u} k) ℤ :=
  CochainComplex.of (hochX (k := k) (A := A) (M := M)) (hochD l r) (hochD_comp h)

/-- Model of `HochschildCochainComplex` (the general construction): the Hochschild complex
`C^•(A; M)` of every `A`-bimodule `(M, l, r)`, `n`-cochains in degree `n`, differential
`hochschildCoboundary l r`. -/
def hochschildComplex (h : IsBimodule l r) :
    HochschildCochainComplex (k := k) (fun a m => l a m) (fun a m => r a m) where
  complex := hochComplex h
  isZero_X_of_neg n hn := by
    match n, hn with
    | Int.negSucc _, _ =>
      change IsZero (ModuleCat.of k PUnit)
      exact ModuleCat.isZero_of_subsingleton _
  iso n := Iso.refl (ModuleCat.of k (MultilinearMap k (fun _ : Fin n => A) M))
  d_apply n f a := by
    have : (hochComplex h).d (n : ℤ) ((n + 1 : ℕ) : ℤ) =
        ModuleCat.ofHom (hochschildMap l r n) := CochainComplex.of_d _ _ (n : ℤ)
    rw [this]
    exact hochschildMap_apply l r n f a

end Multilinear

section Models

variable (k : Type u) [CommRing k] (A : Type u) [Ring A] [Algebra k A]

/-- `A` is a bimodule over itself by left and right multiplication. -/
theorem isBimodule_mul : IsBimodule (LinearMap.mul k A) (LinearMap.mul k A).flip where
  left_mul a b m := mul_assoc a b m
  right_mul a b m := (mul_assoc m a b).symm
  left_right a b m := (mul_assoc a m b).symm

/-- The Chas–Sullivan complex `C^•(A; A)` of every `k`-algebra `A`. -/
def chasSullivanComplex :
    HochschildCochainComplex (k := k) (A := A) (M := A) (· * ·) (fun a m => m * a) :=
  hochschildComplex (isBimodule_mul k A)

variable {k A} {B C : Type u} [AddCommGroup B] [Module k B] [Module A B] [IsScalarTower k A B]
  [AddCommGroup C] [Module k C] [Module A C] [IsScalarTower k A C]

/-- The left action `φ ↦ a φ(-)` on `Hom_k(B, C)`. -/
def cobarLeft : A →ₗ[k] (B →ₗ[k] C) →ₗ[k] (B →ₗ[k] C) where
  toFun a := LinearMap.llcomp k B C C (DistribSMul.toLinearMap k C a)
  map_add' a b := by ext; simp [add_smul]
  map_smul' c a := by ext; simp [smul_assoc]

/-- The right action `φ ↦ φ(a -)` on `Hom_k(B, C)`. -/
def cobarRight : A →ₗ[k] (B →ₗ[k] C) →ₗ[k] (B →ₗ[k] C) where
  toFun a := (LinearMap.llcomp k B B C).flip (DistribSMul.toLinearMap k B a)
  map_add' a b := by ext; simp [add_smul]
  map_smul' c a := by ext; simp [smul_assoc]

theorem isBimodule_cobar :
    IsBimodule (cobarLeft (k := k) (A := A) (B := B) (C := C)) cobarRight where
  left_mul a b φ := by ext; simp [cobarLeft, mul_smul]
  right_mul a b φ := by ext; simp [cobarRight, mul_smul]
  left_right a b φ := by ext; simp [cobarLeft, cobarRight]

variable (k A B C) in
/-- The cobar complex `B_A(B; C)` of every pair of `A`-modules. -/
def cobarComplex : HochschildCochainComplex (k := k) (A := A) (M := B →ₗ[k] C)
    (fun a φ => DistribSMul.toLinearMap k C a ∘ₗ φ)
    (fun a φ => φ ∘ₗ DistribSMul.toLinearMap k B a) :=
  hochschildComplex isBimodule_cobar

end Models

/-- Model of `HochschildCochainComplex` at a non-commutative algebra: the Hochschild complex
`C^•(M₂(ℚ); M₂(ℚ))` of the `2 × 2` matrices acting on themselves on both sides. -/
def chasSullivanComplexMatrix : HochschildCochainComplex (k := ℚ)
    (A := Matrix (Fin 2) (Fin 2) ℚ) (M := Matrix (Fin 2) (Fin 2) ℚ) (· * ·) (fun a m => m * a) :=
  chasSullivanComplex ℚ _

/-- Model of `HochschildCochainComplex`, stated at the structure itself: the Hochschild complex
`C^•(M₂(ℚ); M₂(ℚ))` of the non-commutative algebra `A = M₂(ℚ)` (standing in for `Ω(X)`, Moore–Segal
§6.2, eqs. 6.8-6.10) with coefficients in `A` acting on itself on both sides, `n`-cochains
`Aⁿ → A` in degree `n` and differential `hochschildCoboundary`. -/
def hochschildComplexMatrix : HochschildCochainComplex (k := ℚ) (A := Matrix (Fin 2) (Fin 2) ℚ)
    (M := Matrix (Fin 2) (Fin 2) ℚ) (· * ·) (fun a m => m * a) :=
  chasSullivanComplex ℚ _

/-- `∫_{S²}` on `H*(S²; ℂ) = ℂ[ε]/(ε²)`: the coefficient of the top class `ε`. -/
def integralSphere : DualNumber ℂ →ₗ[ℂ] ℂ := sndHom ℂ ℂ

instance : Module.Finite ℂ (DualNumber ℂ) :=
  inferInstanceAs (Module.Finite ℂ (ℂ × ℂ))

theorem integralSphere_apply (x : DualNumber ℂ) : integralSphere x = x.snd := rfl

theorem integralSphere_isFrobeniusForm : integralSphere.IsFrobeniusForm where
  finite := inferInstance
  eq_bot_of_le_ker I hI := by
    rw [eq_bot_iff]
    intro x hx
    have h1 : x.snd = 0 := hI x hx
    have h2 : x.fst = 0 := by
      have := hI _ (I.mul_mem_left (inr 1) hx)
      rw [integralSphere_apply, snd_mul, fst_inr, snd_inr, zero_smul, zero_add] at this
      simpa using this
    exact (Submodule.mem_bot _).2 (TrivSqZeroExt.ext h2 h1)

theorem integralPoint_isFrobeniusForm : (LinearMap.id : ℂ →ₗ[ℂ] ℂ).IsFrobeniusForm where
  finite := inferInstance
  eq_bot_of_le_ker I hI := by
    rw [eq_bot_iff]
    intro x hx
    exact (Submodule.mem_bot _).2 (hI x hx)

/-- The projection formula for a point `f : pt ↪ S²` (Moore–Segal §6.1, eqs. 6.3-6.5, `X = S²`,
`Y = pt`): `f*` is evaluation of the degree-`0` part, `f_*(h) = h ε` (the Poincaré dual of a point
is the top class), and `∫_X f_*(h) c = h f*(c)`. This is a statement on the ungraded cohomology
rings; it is not a model of the graded structure `SubmanifoldBrane`. -/
theorem integralSphere_pushforward_mul (h : ℂ) (c : DualNumber ℂ) :
    integralSphere (inrHom ℂ ℂ h * c : DualNumber ℂ) = h * fstHom ℂ ℂ ℂ c := by
  rw [integralSphere_apply, inrHom_apply, snd_mul, fst_inr, snd_inr, zero_smul, zero_add]
  simp [mul_comm]

/-- The ungraded data of a D-brane on a submanifold `f : Y → X` (Moore–Segal §6.1, eqs. 6.3-6.5), on
the ungraded cohomology rings `C = H*(X; ℂ)` and `H = H*(Y; ℂ)`. `SubmanifoldBrane` is now a graded
structure, so the ungraded notion that `pointInSphere` uses is stated here. -/
structure UngradedSubmanifoldBrane (C H : Type) [CommRing C] [Algebra ℂ C] [CommRing H]
    [Algebra ℂ H] where
  /-- The integral `∫_X`. -/
  integralX : C →ₗ[ℂ] ℂ
  /-- The integral `∫_Y`. -/
  integralY : H →ₗ[ℂ] ℂ
  integralX_isFrobeniusForm : integralX.IsFrobeniusForm
  integralY_isFrobeniusForm : integralY.IsFrobeniusForm
  /-- The pullback `f*`. -/
  pullback : C →ₐ[ℂ] H
  /-- The pushforward `f_*`. -/
  pushforward : H →ₗ[ℂ] C
  integralX_pushforward_mul : ∀ (h : H) (c : C),
    integralX (pushforward h * c) = integralY (h * pullback c)
  /-- The Chan–Paton rank `N`. -/
  rank : ℕ
  /-- The constant `θ_o` of the open-string trace. -/
  openConstant : ℂ
  openConstant_isUnit : IsUnit openConstant

/-- Model of `UngradedSubmanifoldBrane` (not of the graded structure `SubmanifoldBrane`): the D-brane
of Chan–Paton rank `1` on a point `f : pt ↪ S²` (Moore–Segal §6.1, eqs. 6.3-6.5, `X = S²`, `Y = pt`,
`N = 1`, `θ_o = 1`): `C = H*(S²; ℂ)`, `H = H*(pt; ℂ) = ℂ`, `f*` evaluation of the degree-`0` part,
`f_*(h) = h ε` (the Poincaré dual of a point is the top class),
`∫_X f_*(h) c = h f*(c) = ∫_Y h f*(c)`. -/
def pointInSphere : UngradedSubmanifoldBrane (DualNumber ℂ) ℂ where
  integralX := integralSphere
  integralY := LinearMap.id
  integralX_isFrobeniusForm := integralSphere_isFrobeniusForm
  integralY_isFrobeniusForm := integralPoint_isFrobeniusForm
  pullback := fstHom ℂ ℂ ℂ
  pushforward := inrHom ℂ ℂ
  integralX_pushforward_mul h c := integralSphere_pushforward_mul h c
  rank := 1
  openConstant := 1
  openConstant_isUnit := isUnit_one

section Line

open Polynomial

theorem monic_X_pow_three : (X ^ 3 : ℂ[X]).Monic := monic_X_pow 3

/-- `H*(CP²; ℂ) = ℂ[x]/(x³)`. -/
abbrev CohCP2 : Type := AdjoinRoot (X ^ 3 : ℂ[X])

theorem coeff_modByMonic_X_pow_three (p : ℂ[X]) {i : ℕ} (hi : i < 3) :
    (p %ₘ X ^ 3).coeff i = p.coeff i := by
  have h := congrArg (fun q : ℂ[X] => q.coeff i) (modByMonic_add_div p (X ^ 3))
  simp only [coeff_add, coeff_X_pow_mul', if_neg (show ¬ 3 ≤ i by omega), add_zero] at h
  exact h

/-- `∫_{CP²}`: the coefficient of the top class `x²`. -/
def integralCP2 : CohCP2 →ₗ[ℂ] ℂ :=
  lcoeff ℂ 2 ∘ₗ AdjoinRoot.modByMonicHom monic_X_pow_three

theorem integralCP2_mk (p : ℂ[X]) : integralCP2 (AdjoinRoot.mk _ p) = p.coeff 2 := by
  simp only [integralCP2, LinearMap.comp_apply, AdjoinRoot.modByMonicHom_mk, lcoeff_apply]
  exact coeff_modByMonic_X_pow_three p (by norm_num)

theorem integralCP2_root_mul (p : ℂ[X]) :
    integralCP2 (AdjoinRoot.root _ * AdjoinRoot.mk _ p) = p.coeff 1 := by
  rw [← AdjoinRoot.mk_X, ← map_mul, integralCP2_mk, coeff_X_mul]

theorem integralCP2_root_sq_mul (p : ℂ[X]) :
    integralCP2 (AdjoinRoot.root _ ^ 2 * AdjoinRoot.mk _ p) = p.coeff 0 := by
  rw [← AdjoinRoot.mk_X, ← map_pow, ← map_mul, integralCP2_mk, coeff_X_pow_mul']
  simp

theorem integralCP2_isFrobeniusForm : integralCP2.IsFrobeniusForm where
  finite := (AdjoinRoot.powerBasis' monic_X_pow_three).finite
  eq_bot_of_le_ker I hI := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
    have h2 : p.coeff 2 = 0 := by rw [← integralCP2_mk]; exact hI _ hx
    have h1 : p.coeff 1 = 0 := by
      rw [← integralCP2_root_mul]; exact hI _ (I.mul_mem_left _ hx)
    have h0 : p.coeff 0 = 0 := by
      rw [← integralCP2_root_sq_mul]; exact hI _ (I.mul_mem_left _ hx)
    have hdeg : (p %ₘ X ^ 3).natDegree < 3 := by
      have := natDegree_modByMonic_lt p monic_X_pow_three
        (by intro h; simpa using congrArg natDegree h)
      simpa using this
    have hmod : p %ₘ X ^ 3 = 0 := by
      ext i
      rw [coeff_zero]
      obtain hi | hi : i < 3 ∨ 3 ≤ i := by omega
      · rw [coeff_modByMonic_X_pow_three p hi]
        interval_cases i <;> assumption
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
    rw [Submodule.mem_bot, ← AdjoinRoot.mk_leftInverse monic_X_pow_three (AdjoinRoot.mk _ p),
      AdjoinRoot.modByMonicHom_mk, hmod, map_zero]

theorem aeval_eps_fst (p : ℂ[X]) : (aeval (DualNumber.eps : DualNumber ℂ) p).fst = p.coeff 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    rcases n with _ | _ | n
    · simp [TrivSqZeroExt.algebraMap_eq_inl, coeff_monomial]
    · simp [TrivSqZeroExt.algebraMap_eq_inl, coeff_monomial]
    · simp [pow_succ, DualNumber.eps_mul_eps, coeff_monomial]

theorem aeval_eps_snd (p : ℂ[X]) : (aeval (DualNumber.eps : DualNumber ℂ) p).snd = p.coeff 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    rcases n with _ | _ | n
    · simp [TrivSqZeroExt.algebraMap_eq_inl, coeff_monomial]
    · simp [TrivSqZeroExt.algebraMap_eq_inl, coeff_monomial]
    · simp [pow_succ, DualNumber.eps_mul_eps, coeff_monomial]

theorem eval₂_eps_X_pow_three :
    eval₂ (Algebra.ofId ℂ (DualNumber ℂ) : ℂ →+* DualNumber ℂ) DualNumber.eps (X ^ 3) = 0 := by
  simp [pow_succ, DualNumber.eps_mul_eps]

/-- `f* : H*(CP²) → H*(CP¹)`, `x ↦ y`. -/
def pullbackCP1 : CohCP2 →ₐ[ℂ] DualNumber ℂ :=
  AdjoinRoot.liftAlgHom (X ^ 3) (Algebra.ofId ℂ _) DualNumber.eps eval₂_eps_X_pow_three

theorem pullbackCP1_mk (p : ℂ[X]) :
    pullbackCP1 (AdjoinRoot.mk _ p) = aeval (DualNumber.eps : DualNumber ℂ) p := rfl

/-- `f_* : H*(CP¹) → H*(CP²)`, `1 ↦ x`, `y ↦ x²` (Poincaré duals of the line and the point). -/
def pushforwardCP1 : DualNumber ℂ →ₗ[ℂ] CohCP2 :=
  (fstHom ℂ ℂ ℂ).toLinearMap.smulRight (AdjoinRoot.root _) +
    (sndHom ℂ ℂ).smulRight (AdjoinRoot.root _ ^ 2)

theorem pushforwardCP1_apply (h : DualNumber ℂ) :
    pushforwardCP1 h = h.fst • AdjoinRoot.root _ + h.snd • AdjoinRoot.root _ ^ 2 := rfl

/-- The projection formula for the line `f : CP¹ ⊂ CP²` (Moore–Segal §6.1, eqs. 6.3-6.5,
`X = CP²`, `Y = CP¹`): `f*(x) = y`, `f_*(1) = x`, `f_*(y) = x²`, and
`∫_X f_*(h) c = ∫_Y h f*(c)`. This is a statement on the ungraded cohomology rings; it is not a
model of the graded structure `SubmanifoldBrane`. -/
theorem integralCP2_pushforward_mul (h : DualNumber ℂ) (c : CohCP2) :
    integralCP2 (pushforwardCP1 h * c) = integralSphere (h * pullbackCP1 c) := by
  induction c using AdjoinRoot.induction_on with
  | ih p =>
    rw [pushforwardCP1_apply, add_mul, smul_mul_assoc, smul_mul_assoc, map_add, map_smul,
      map_smul, integralCP2_root_mul, integralCP2_root_sq_mul, integralSphere_apply,
      pullbackCP1_mk, snd_mul, aeval_eps_fst, aeval_eps_snd]
    simp [smul_eq_mul, mul_comm]

end Line

section Yoneda

open GradedLinearQuiver Quiver

variable (k : Type u) [CommRing k]

/-- `B_{Ω(pt)}(Ω(pt); Ω(pt))` over a commutative ring `k`. -/
def cobarPoint : HochschildCochainComplex (k := k) (A := k) (M := k →ₗ[k] k)
    (fun a φ => DistribSMul.toLinearMap k k a ∘ₗ φ)
    (fun a φ => φ ∘ₗ DistribSMul.toLinearMap k k a) :=
  pointHochschild _ _ (fun a φ => by ext; simp) (fun a φ => by ext; simpa using φ.map_smul a 1)

/-- `Ω(pt) = k` on the one object `pt`. -/
abbrev ptM : PUnit.{u + 1} → Type u := fun _ => k

/-- The cobar complexes of `B̂` on the one object `pt`. -/
def ptCobar : ∀ Y Z : PUnit.{u + 1}, CobarComplex k k (ptM k Y) (ptM k Z) :=
  fun _ _ => cobarPoint k

/-- The hom module `⊕ₙ Ǒⁿ` of `B̂` on `pt`. -/
abbrev ptH : Type u := DirectSum ℤ fun n => (cobarPoint k).complex.X n

/-- The inclusion of the `p`-cochains into `⊕ₙ Ǒⁿ`. -/
def ptLof (p : ℕ) : MultilinearMap k (fun _ : Fin p => k) (k →ₗ[k] k) →ₗ[k] ptH k :=
  DirectSum.lof k ℤ (fun n => (cobarPoint k).complex.X n) (p : ℤ)

/-- The basis cochain `(a₁, …, a_p) ↦ (∏ aᵢ) • id` of degree `p`. -/
def ptE (p : ℕ) : ptH k := ptLof k p (MultilinearMap.mkPiRing k (Fin p) (LinearMap.id : k →ₗ[k] k))

/-- The total cobar differential on `⊕ₙ Ǒⁿ`. -/
def ptD : ptH k →ₗ[k] ptH k :=
  DirectSum.toModule k ℤ _ fun n =>
    DirectSum.lof k ℤ (fun n => (cobarPoint k).complex.X n) (n + 1) ∘ₗ
      ((cobarPoint k).complex.d n (n + 1)).hom

/-- The sign `ε(p, q) = (-1)^{p (q + 1)}` of the Yoneda product. -/
def ptε (p q : ℕ) : ℤˣ := ((p * (q + 1) : ℕ) : ℤ).negOnePow

/-- `φ ↦ ((a₁, …, a_p) ↦ (∏ aᵢ) • φ)`, linear in `φ`. -/
def ptMk (p : ℕ) : (k →ₗ[k] k) →ₗ[k] MultilinearMap k (fun _ : Fin p => k) (k →ₗ[k] k) where
  toFun φ := MultilinearMap.mkPiRing k (Fin p) φ
  map_add' φ ψ := by ext; simp [MultilinearMap.mkPiRing_apply]
  map_smul' c φ := by ext; simp [MultilinearMap.mkPiRing_apply]

/-- `f ↦ f (1, …, 1)`. -/
def ptEv (p : ℕ) : MultilinearMap k (fun _ : Fin p => k) (k →ₗ[k] k) →ₗ[k] (k →ₗ[k] k) where
  toFun f := f 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The signed Yoneda product of a `p`- and a `q`-cochain of the point:
`(f, g) ↦ ε(p, q) • ((a₁, …, a_{q+p}) ↦ (∏ aᵢ) • (g 1 ∘ f 1))`. -/
def ptYoneda (p q : ℕ) : MultilinearMap k (fun _ : Fin p => k) (k →ₗ[k] k) →ₗ[k]
    MultilinearMap k (fun _ : Fin q => k) (k →ₗ[k] k) →ₗ[k] ptH k :=
  (((LinearMap.llcomp k k k k).flip ∘ₗ ptEv k p).compl₂ (ptEv k q)).compr₂
    ((ptε p q : ℤ) • ((DirectSum.lof k ℤ (fun n => (cobarPoint k).complex.X n) ((q + p : ℕ) : ℤ) :
      MultilinearMap k (fun _ : Fin (q + p) => k) (k →ₗ[k] k) →ₗ[k] ptH k) ∘ₗ ptMk k (q + p)))

theorem ptYoneda_apply (p q : ℕ) (f : MultilinearMap k (fun _ : Fin p => k) (k →ₗ[k] k))
    (g : MultilinearMap k (fun _ : Fin q => k) (k →ₗ[k] k)) :
    ptYoneda k p q f g = (ptε p q : ℤ) • DirectSum.lof k ℤ (fun n => (cobarPoint k).complex.X n)
      ((q + p : ℕ) : ℤ) (MultilinearMap.mkPiRing k (Fin (q + p)) (g 1 ∘ₗ f 1)) := rfl

theorem ptε_leibniz (p q : ℕ) :
    (ptε p q : ℤ) * pointCoeff (q + p) + pointCoeff p * (ptε (p + 1) q : ℤ) +
      (((p : ℤ) - 1).negOnePow : ℤ) * (pointCoeff q * (ptε p (q + 1) : ℤ)) = 0 := by
  simp only [ptε, Int.coe_negOnePow_natCast, pointCoeff_eq, Int.negOnePow_sub,
    Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one, neg_one_pow_eq_ite,
    Nat.even_mul, Nat.even_add, Nat.even_add_one]
  by_cases hp : Even p <;> by_cases hq : Even q <;> simp [hp, hq]

theorem ptε_assoc (p q r : ℕ) :
    (ptε p q : ℤ) * (ptε (q + p) r : ℤ) +
      (((p : ℤ) - 1).negOnePow : ℤ) * ((ptε q r : ℤ) * (ptε p (r + q) : ℤ)) = 0 := by
  simp only [ptε, Int.coe_negOnePow_natCast, Int.negOnePow_sub,
    Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one, neg_one_pow_eq_ite,
    Nat.even_mul, Nat.even_add, Nat.even_add_one]
  by_cases hp : Even p <;> by_cases hq : Even q <;> by_cases hr : Even r <;> simp [hp, hq, hr]

/-- Components of the signed Yoneda product (zero in negative degrees). -/
def ptY : ∀ p q : ℤ, (cobarPoint k).complex.X p →ₗ[k] (cobarPoint k).complex.X q →ₗ[k] ptH k
  | Int.ofNat p, Int.ofNat q => ptYoneda k p q
  | _, _ => 0

/-- The signed Yoneda product on `⊕ₙ Ǒⁿ`. -/
def ptm : ptH k →ₗ[k] ptH k →ₗ[k] ptH k :=
  DirectSum.toModule k ℤ _ fun p =>
    (DirectSum.toModule k ℤ _ fun q => (ptY k p q).flip).flip

theorem ptD_lof (n : ℤ) (x : (cobarPoint k).complex.X n) :
    ptD k (DirectSum.lof k ℤ _ n x) = DirectSum.lof k ℤ (fun n => (cobarPoint k).complex.X n)
      (n + 1) (((cobarPoint k).complex.d n (n + 1)).hom x) := by
  rw [ptD, DirectSum.toModule_lof, LinearMap.comp_apply]

theorem mkPiRing_one_id (p : ℕ) :
    (MultilinearMap.mkPiRing k (Fin p) (LinearMap.id : k →ₗ[k] k)) 1 = LinearMap.id := by
  simp [MultilinearMap.mkPiRing_apply]

theorem ptD_ptLof (p : ℕ) (f : MultilinearMap k (fun _ : Fin p => k) (k →ₗ[k] k)) :
    ptD k (ptLof k p f) = ptLof k (p + 1) (pointDiff k (k →ₗ[k] k) p f) := by
  have hd : (cobarPoint k).complex.d (p : ℤ) ((p + 1 : ℕ) : ℤ) =
      ModuleCat.ofHom (pointDiff k (k →ₗ[k] k) p) := CochainComplex.of_d _ _ (p : ℤ)
  refine (ptD_lof k _ _).trans ?_
  change DirectSum.lof k ℤ (fun n => (cobarPoint k).complex.X n) ((p + 1 : ℕ) : ℤ)
    (((cobarPoint k).complex.d (p : ℤ) ((p + 1 : ℕ) : ℤ)).hom f) = _
  rw [hd]
  rfl

theorem ptD_e (p : ℕ) : ptD k (ptE k p) = pointCoeff p • ptE k (p + 1) := by
  rw [ptE, ptD_ptLof, ptE, ← map_zsmul]
  congr 1
  change pointCoeff p • MultilinearMap.mkPiRing k (Fin (p + 1)) _ = _
  rw [mkPiRing_one_id]

theorem ptm_lof (p q : ℤ) (x : (cobarPoint k).complex.X p) (y : (cobarPoint k).complex.X q) :
    ptm k (DirectSum.lof k ℤ _ p x) (DirectSum.lof k ℤ _ q y) = ptY k p q x y := by
  simp [ptm, DirectSum.toModule_lof, LinearMap.flip_apply]

theorem ptm_e (p q : ℕ) : ptm k (ptE k p) (ptE k q) = (ptε p q : ℤ) • ptE k (q + p) := by
  rw [ptE, ptE, ptLof, ptLof]
  refine (ptm_lof k _ _ _ _).trans ?_
  change ptYoneda k p q _ _ = _
  rw [ptYoneda_apply, mkPiRing_one_id, mkPiRing_one_id]
  rfl

/-- A homogeneous element of `⊕ₙ Ǒⁿ` is `0` or a multiple of a basis cochain `ptE p`. -/
theorem eq_zero_or_eq_smul_ptE {n : ℤ} {y : ptH k}
    (hy : y ∈ LinearMap.range (DirectSum.lof k ℤ (fun n => (cobarPoint k).complex.X n) n)) :
    y = 0 ∨ ∃ (p : ℕ) (c : k), n = p ∧ y = c • ptE k p := by
  obtain ⟨x, rfl⟩ := hy
  match n, x with
  | Int.negSucc _, x =>
    left
    rw [show x = 0 from Subsingleton.elim (α := PUnit.{u + 1}) _ _, map_zero]
  | Int.ofNat p, (x : MultilinearMap k (fun _ : Fin p => k) (k →ₗ[k] k)) =>
    right
    refine ⟨p, x 1 1, rfl, ?_⟩
    change ptLof k p x = _
    rw [ptE, ← map_smul]
    refine congrArg (ptLof k p) (MultilinearMap.ext fun a => LinearMap.ext fun b => ?_)
    change x a b = ((x 1 1) • MultilinearMap.mkPiRing k (Fin p) (LinearMap.id : k →ₗ[k] k)) a b
    rw [multilinear_apply_eq k _ x a]
    simp only [LinearMap.smul_apply, smul_apply, MultilinearMap.mkPiRing_apply,
      LinearMap.id_apply, smul_eq_mul]
    have hb : (x 1) b = b * (x 1) 1 := by
      rw [← smul_eq_mul b, ← map_smul, smul_eq_mul, mul_one]
    rw [hb]
    ring

/-- The degree-`n` part of `⊕ₙ Ǒⁿ`. -/
abbrev ptDeg (n : ℤ) : Submodule k (ptH k) :=
  LinearMap.range (DirectSum.lof k ℤ (fun n => (cobarPoint k).complex.X n) n)

variable {k} in
theorem ptD_ptD {n : ℤ} {y : ptH k} (hy : y ∈ ptDeg k n) : ptD k (ptD k y) = 0 := by
  rcases eq_zero_or_eq_smul_ptE k hy with rfl | ⟨p, c, rfl, rfl⟩
  · simp
  simp only [map_smul, map_zsmul, ptD_e, smul_smul]
  rw [pointCoeff_mul_succ, zero_smul, smul_zero]

variable {k} in
theorem ptLeibniz {n n' : ℤ} {y y' : ptH k} (hy : y ∈ ptDeg k n) (hy' : y' ∈ ptDeg k n') :
    ptD k (ptm k y y') + ptm k (ptD k y) y' + ((n - 1).negOnePow : ℤ) • ptm k y (ptD k y') = 0 := by
  rcases eq_zero_or_eq_smul_ptE k hy with rfl | ⟨p, c, rfl, rfl⟩
  · simp
  rcases eq_zero_or_eq_smul_ptE k hy' with rfl | ⟨q, c', rfl, rfl⟩
  · simp
  simp only [map_smul, map_zsmul, LinearMap.smul_apply, ptD_e, ptm_e]
  rw [show q + (p + 1) = q + p + 1 by omega, show q + 1 + p = q + p + 1 by omega]
  simp only [← Int.cast_smul_eq_zsmul k, smul_smul, ← add_smul]
  refine smul_eq_zero_of_left ?_ _
  have h := congrArg (Int.cast : ℤ → k) (ptε_leibniz p q)
  push_cast at h
  linear_combination (c' * c) * h

variable {k} in
theorem ptAssoc {n n' n'' : ℤ} {y y' y'' : ptH k} (hy : y ∈ ptDeg k n) (hy' : y' ∈ ptDeg k n')
    (hy'' : y'' ∈ ptDeg k n'') :
    ptm k (ptm k y y') y'' + ((n - 1).negOnePow : ℤ) • ptm k y (ptm k y' y'') = 0 := by
  rcases eq_zero_or_eq_smul_ptE k hy with rfl | ⟨p, c, rfl, rfl⟩
  · simp
  rcases eq_zero_or_eq_smul_ptE k hy' with rfl | ⟨q, c', rfl, rfl⟩
  · simp
  rcases eq_zero_or_eq_smul_ptE k hy'' with rfl | ⟨r, c'', rfl, rfl⟩
  · simp
  simp only [map_smul, map_zsmul, LinearMap.smul_apply, ptm_e]
  rw [show r + q + p = r + (q + p) by omega]
  simp only [← Int.cast_smul_eq_zsmul k, smul_smul, ← add_smul]
  refine smul_eq_zero_of_left ?_ _
  have h := congrArg (Int.cast : ℤ → k) (ptε_assoc p q r)
  push_cast at h
  linear_combination (c'' * c' * c) * h

/-- The graded quiver of `B̂` on the one object `pt`. -/
abbrev ptQ : GradedLinearQuiver.{u, u} k := cobarQuiver (ptCobar k)

variable {k}

/-- The morphism of an arrow of `ptQ`. -/
def ptVal {Y Z : (ptQ k).Obj} (e : Y ⟶ Z) : ptH k := e.2.1

/-- The morphisms of a tuple, first to last. -/
def ptVals {Y : (ptQ k).Obj} : ∀ {Z : (ptQ k).Obj}, Path Y Z → List (ptH k)
  | _, .nil => []
  | _, .cons p e => ptVals p ++ [ptVal e]

/-- `[a] ↦ μ¹ a`, `[a, b] ↦ μ²(b, a)`, all other lists `↦ 0`. -/
def ptG : List (ptH k) → ptH k
  | [a] => ptD k a
  | [a, b] => ptm k a b
  | _ => 0

@[simp] theorem ptG_nil : ptG ([] : List (ptH k)) = 0 := rfl
@[simp] theorem ptG_one (a : ptH k) : ptG [a] = ptD k a := rfl
@[simp] theorem ptG_two (a b : ptH k) : ptG [a, b] = ptm k a b := rfl
@[simp] theorem ptG_three (a b c : ptH k) (l : List (ptH k)) : ptG (a :: b :: c :: l) = 0 := rfl

theorem ptVal_mem {Y Z : (ptQ k).Obj} (e : Y ⟶ Z) : ptVal e ∈ ptDeg k e.1 := e.2.2

theorem ptVals_comp {Y Z : (ptQ k).Obj} (p : Path Y Z) : ∀ {W : (ptQ k).Obj} (q : Path Z W),
    ptVals (p.comp q) = ptVals p ++ ptVals q
  | _, .nil => by simp [ptVals]
  | _, .cons q e => by simp [ptVals, ptVals_comp p q]

theorem length_ptVals {Y : (ptQ k).Obj} :
    ∀ {Z : (ptQ k).Obj} (p : Path Y Z), (ptVals p).length = p.length
  | _, .nil => rfl
  | _, .cons p e => by simp [ptVals, length_ptVals p]

theorem ptG_of_length (l : List (ptH k)) (h1 : l.length ≠ 1) (h2 : l.length ≠ 2) : ptG l = 0 := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp_all [ptG]

theorem ptG_add (l₁ l₂ : List (ptH k)) (x y : ptH k) :
    ptG (l₁ ++ (x + y) :: l₂) = ptG (l₁ ++ x :: l₂) + ptG (l₁ ++ y :: l₂) := by
  rcases l₁ with _ | ⟨a, _ | ⟨b, l₁⟩⟩ <;> rcases l₂ with _ | ⟨c, _ | ⟨d, l₂⟩⟩ <;>
    simp [ptG]

theorem ptG_smul (l₁ l₂ : List (ptH k)) (c : k) (x : ptH k) :
    ptG (l₁ ++ (c • x) :: l₂) = c • ptG (l₁ ++ x :: l₂) := by
  rcases l₁ with _ | ⟨a, _ | ⟨b, l₁⟩⟩ <;> rcases l₂ with _ | ⟨d, _ | ⟨e, l₂⟩⟩ <;>
    simp [ptG]

theorem ptMem_splits {Y : (ptQ k).Obj} : ∀ {Z : (ptQ k).Obj} (t : Path Y Z),
    ∀ a ∈ splits t, a.2.1.length + a.2.2.length = t.length
  | _, .nil => by simp [splits]
  | _, .cons t e => by
    intro a ha
    simp only [splits, List.mem_append, List.mem_map, List.mem_singleton] at ha
    rcases ha with ⟨b, hb, rfl⟩ | rfl
    · simp [← ptMem_splits t b hb, Nat.add_assoc]
    · simp

theorem ptMem_of_eq {Y Z : (ptQ k).Obj} {m n : ℤ} {y : (ptQ k).Hom Y Z} (h : m = n)
    (hy : y ∈ (ptQ k).homDeg Y Z n) : y ∈ (ptQ k).homDeg Y Z m := h ▸ hy

theorem ptμ_mem {Y Z : (ptQ k).Obj} (p : Path Y Z) :
    (ptG (ptVals p) : (ptQ k).Hom Y Z) ∈ (ptQ k).homDeg Y Z (pathDeg p + 2 - p.length) := by
  rcases p with _ | ⟨_ | ⟨_ | ⟨p, z⟩, ⟨n, a, ha⟩⟩, ⟨n', b, hb⟩⟩
  · exact zero_mem _
  · obtain ⟨x, rfl⟩ := hb
    refine ptMem_of_eq (n := n' + 1) (by simp [pathDeg]; ring) ?_
    exact ⟨_, (ptD_lof k n' x).symm⟩
  · obtain ⟨x, rfl⟩ := ha
    obtain ⟨x', rfl⟩ := hb
    refine ptMem_of_eq (n := n + n') (by simp [pathDeg]) ?_
    show ptm k (DirectSum.lof k ℤ (fun n => (cobarPoint k).complex.X n) n x)
      (DirectSum.lof k ℤ (fun n => (cobarPoint k).complex.X n) n' x') ∈ ptDeg k _
    rw [ptm_lof k n n' x x']
    rcases n with p | p <;> rcases n' with q | q
    · rw [show Int.ofNat p + Int.ofNat q = ((q + p : ℕ) : ℤ) by simp; omega]
      change ptYoneda k p q x x' ∈ ptDeg k _
      rw [ptYoneda_apply k p q x x']
      exact Submodule.smul_of_tower_mem _ _ (LinearMap.mem_range_self _ _)
    all_goals exact zero_mem _
  · rw [ptG_of_length _ (by simp [ptVals, length_ptVals]) (by simp [ptVals, length_ptVals])]
    exact zero_mem _

theorem ptRel1 {n : ℤ} {c : ptH k} (hc : c ∈ ptDeg k n) :
    (1 : ℤ) • ptG [0, c] + (1 : ℤ) • ptD k (ptG [c]) + ((n - 1).negOnePow : ℤ) • ptG ([c] ++ [0])
      = 0 := by
  simp [ptD_ptD hc]

theorem ptRel2 {n n' : ℤ} {b c : ptH k} (hb : b ∈ ptDeg k n) (hc : c ∈ ptDeg k n') :
    (1 : ℤ) • ptG (0 :: ([b] ++ [c])) + ((1 : ℤ) • ptG [ptG [b], c] +
      (1 : ℤ) • ptD k (ptG ([b] ++ [c]))) + (((n - 1).negOnePow : ℤ) • ptG ([b] ++ [0, c]) +
      ((n - 1).negOnePow : ℤ) • ptG ([b] ++ [ptG [c]]) +
      ((n + n' - 2).negOnePow : ℤ) • ptG ([b] ++ ([c] ++ [0]))) = 0 := by
  simp only [List.singleton_append, List.cons_append, List.nil_append, ptG_two, ptG_one,
    ptG_three, map_zero, LinearMap.zero_apply, smul_zero, one_smul, zero_add, add_zero]
  rw [← ptLeibniz hb hc]
  abel

theorem ptRel3 {n n' n'' : ℤ} {a b c : ptH k} (ha : a ∈ ptDeg k n) (hb : b ∈ ptDeg k n')
    (hc : c ∈ ptDeg k n'') :
    (1 : ℤ) • ptG (0 :: ([a] ++ ([b] ++ [c]))) + ((1 : ℤ) • ptG (ptG [a] :: ([b] ++ [c])) +
      ((1 : ℤ) • ptG [ptG ([a] ++ [b]), c] + (1 : ℤ) • ptD k (ptG ([a] ++ ([b] ++ [c]))))) +
      (((n - 1).negOnePow : ℤ) • ptG ([a] ++ 0 :: ([b] ++ [c])) +
        (((n - 1).negOnePow : ℤ) • ptG ([a] ++ [ptG [b], c]) +
          ((n - 1).negOnePow : ℤ) • ptG ([a] ++ [ptG ([b] ++ [c])])) +
        (((n + n' - 2).negOnePow : ℤ) • ptG ([a] ++ ([b] ++ [0, c])) +
          ((n + n' - 2).negOnePow : ℤ) • ptG ([a] ++ ([b] ++ [ptG [c]])) +
          ((n + n' + n'' - 3).negOnePow : ℤ) • ptG ([a] ++ ([b] ++ ([c] ++ [0]))))) = 0 := by
  simp only [List.singleton_append, List.cons_append, List.nil_append, ptG_two, ptG_one,
    ptG_three, map_zero, LinearMap.zero_apply, smul_zero, one_smul, zero_add, add_zero]
  exact ptAssoc ha hb hc

theorem ptμ_relation {Y Z : (ptQ k).Obj} (t : Path Y Z) :
    insertionSum (M := (ptQ k).Hom Y Z) (fun q => ⟨_, ptG (ptVals q), ptμ_mem q⟩)
      (fun p => ptG (ptVals p)) t = 0 := by
  by_cases h3 : t.length ≤ 3
  · rcases t with _ | ⟨_ | ⟨_ | ⟨_ | ⟨p, w⟩, ⟨n, a, ha⟩⟩, ⟨n', b, hb⟩⟩, ⟨n'', c, hc⟩⟩
    · simp [insertionSum, splits, ptVals, ptVal]
      exact smul_zero (M := ℤ) (A := ptH k) _
    · simp [insertionSum, splits, ptVals, ptVal, pathDeg, List.append_assoc]
      exact ptRel1 hc
    · simp [insertionSum, splits, ptVals, ptVal, pathDeg, List.append_assoc]
      exact ptRel2 hb hc
    · simp [insertionSum, splits, ptVals, ptVal, pathDeg, List.append_assoc]
      exact ptRel3 ha hb hc
    · simp only [Path.length_cons] at h3; omega
  · refine List.sum_eq_zero fun _ hx => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    refine List.sum_eq_zero fun _ hy => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    have la := ptMem_splits t a ha
    have lb := ptMem_splits a.2.2 b hb
    refine smul_eq_zero_of_right _ ?_
    show ptG (ptVals ((a.2.1.cons _).comp b.2.2)) = 0
    rw [ptVals_comp, ptVals]
    by_cases hq : b.2.1.length = 1 ∨ b.2.1.length = 2
    · exact ptG_of_length _ (by simp [length_ptVals]; omega) (by simp [length_ptVals]; omega)
    · have hx : ptG (ptVals b.2.1) = 0 :=
        ptG_of_length _ (by rw [length_ptVals]; omega) (by rw [length_ptVals]; omega)
      show ptG (ptVals a.2.1 ++ [ptG (ptVals b.2.1)] ++ ptVals b.2.2) = 0
      rw [hx, List.append_assoc, List.singleton_append]
      simpa using ptG_smul (ptVals a.2.1) (ptVals b.2.2) (0 : k) 0

/-- The dg (hence A∞) structure of `B̂` on `pt`: `μ¹` the cobar differential, `μ²` the signed
Yoneda product, `μ^d = 0` for `d ≥ 3`. -/
def ptAInfinity : AInfinityCategory (ptQ k) where
  μ p := ptG (ptVals p)
  μ_mem := ptμ_mem
  μ_nil _ := rfl
  μ_add p f g s := by
    simp only [ptVals_comp, ptVals, List.append_assoc, List.singleton_append]
    exact ptG_add _ _ _ _
  μ_smul p c f s := by
    simp only [ptVals_comp, ptVals, List.append_assoc, List.singleton_append]
    exact ptG_smul _ _ _ _
  relation := ptμ_relation

variable (k) in
/-- Yoneda composition of cochains of the point: `(g ∘ f)(a) = (∏ aᵢ) • (g 1 ∘ f 1)`. -/
theorem yonedaComp_point {p q : ℕ} (f : MultilinearMap k (fun _ : Fin p => k) (k →ₗ[k] k))
    (g : MultilinearMap k (fun _ : Fin q => k) (k →ₗ[k] k)) :
    yonedaComp f g = MultilinearMap.mkPiRing k (Fin (q + p)) (g 1 ∘ₗ f 1) := by
  ext a x
  rw [yonedaComp_apply, MultilinearMap.mkPiRing_apply, LinearMap.comp_apply,
    multilinear_apply_eq k _ g, multilinear_apply_eq k _ f, Fin.prod_univ_add]
  simp [smul_smul, mul_comm]

variable (k) in
/-- `B̂` for `X = Y = Z = pt`, `Ω(pt) = k`: one object, morphisms the cobar complex
`B_{Ω(pt)}(Ω(pt); Ω(pt))`, `μ¹` the cobar differential, `μ²` Yoneda composition with the sign
`ε(p, q) = (-1)^{p (q + 1)}`. -/
def yonedaPoint : YonedaAInfinityCategory (k := k) k (ptM k) where
  cobar := ptCobar k
  toAInfinityCategory := ptAInfinity
  isDG p hp := ptG_of_length _ (by rw [length_ptVals]; omega) (by rw [length_ptVals]; omega)
  mu1_eq Y Z n x := ptD_lof k n x
  ε := ptε
  mu2_eq Y Z W p q f g := by
    refine (ptm_lof k (p : ℤ) (q : ℤ) f g).trans ?_
    change ptYoneda k p q f g = _
    rw [ptYoneda_apply k p q f g]
    change _ = (ptε p q : ℤ) • ptLof k (q + p) (yonedaComp f g)
    rw [yonedaComp_point k f g]
    rfl

end Yoneda

/-- Model of `YonedaAInfinityCategory`: `B̂` for `X = pt` with the one brane `Y = pt`,
`Ω(pt) = ℝ` (Moore–Segal §6.2, p. 42, at `X = Y = Z = pt`): the cobar complex
`Ǒ = B_ℝ(ℝ; ℝ)` (nonzero in every degree `n ≥ 0`), `μ¹` the cobar differential, `μ²` Yoneda
composition with the sign `ε(p, q) = (-1)^{p (q + 1)}`, `μ^d = 0` for `d ≥ 3`. -/
def yonedaAInfinityPoint : YonedaAInfinityCategory (k := ℝ) ℝ (fun _ : PUnit.{1} => ℝ) :=
  yonedaPoint ℝ

section Unit

open MonoidalCategory

variable {n : ℕ} {C : OrientedBordismCategory.{u} n} (K : Type u) [Field K]
  (S : DisjointUnionMonoidal C)

/-- Model of `NonCompactTQFT`, for every realisation `S` of `Cob(n+1)`: the theory of the
one-dimensional Frobenius algebra `K` (unit `1`, counit `id`), restricted to the cobordisms with
positive boundary. Every state space is `K`, every admissible cobordism acts by `1`,
`ε : K → Z(∅)` is the identity and `μ : K ⊗ K → K` is the multiplication `x ⊗ y ↦ x y`.
Not the zero theory: `Z(Y) = K` is one-dimensional and `Z(W) = id ≠ 0` (`unitTQFT_finrank`,
`unitTQFT_map_ne_zero`).
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §6.2, p. 43 prose.
Catalogue: qt-def-non-compact-theory. -/
def unitTQFT : NonCompactTQFT K S where
  obj _ := 𝟙_ (ModuleCat.{u} K)
  map _ _ := 𝟙 _
  map_id _ _ := rfl
  map_comp _ _ _ _ _ := (Category.comp_id _).symm
  ε := 𝟙 _
  μ _ _ := (λ_ (𝟙_ (ModuleCat.{u} K))).hom
  isIso_ε := inferInstance
  isIso_μ _ _ := inferInstance
  μ_natural _ _ _ _ _ := by simp
  associativity _ _ _ _ := by simp only [Category.comp_id]; monoidal_coherence
  left_unitality _ _ := by simp
  right_unitality _ _ := by
    simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
    monoidal_coherence
  map_twist _ _ _ _ _ x y := by
    change (λ_ (𝟙_ (ModuleCat.{u} K))).hom.hom (x ⊗ₜ[K] y) =
      (λ_ (𝟙_ (ModuleCat.{u} K))).hom.hom (y ⊗ₜ[K] x)
    rw [ModuleCat.MonoidalCategory.leftUnitor_hom_apply,
      ModuleCat.MonoidalCategory.leftUnitor_hom_apply]
    exact mul_comm x y

/-- Every state space of `unitTQFT` is one-dimensional. -/
theorem unitTQFT_finrank (Y : S.Cob) : Module.finrank K ((unitTQFT K S).obj Y) = 1 :=
  Module.finrank_self K

/-- `unitTQFT` is not the zero theory: every admissible cobordism acts by a nonzero map. -/
theorem unitTQFT_map_ne_zero {Y Y' : S.Cob} (f : Y ⟶ Y') (h : S.positiveBoundary f) :
    (unitTQFT K S).map f h ≠ 0 := by
  intro h0
  have := congrArg (fun g : (unitTQFT K S).obj Y ⟶ (unitTQFT K S).obj Y' =>
    (g.hom (1 : K) : K)) h0
  exact one_ne_zero (α := K) this

/-- The product of `unitTQFT` is the multiplication of `K`. -/
theorem unitTQFT_μ_apply (Y Y' : S.Cob) (x y : K) :
    ((unitTQFT K S).μ Y Y').hom (x ⊗ₜ[K] y) = x * y :=
  ModuleCat.MonoidalCategory.leftUnitor_hom_apply (M := 𝟙_ (ModuleCat.{u} K)) x y

/-- Model of `NonCompactTQFT` over `ℂ`: the unit theory `Z ≡ ℂ` on any realisation `S` of
`Cob(n+1)` in universe `0`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §6.2, p. 43 prose.
Catalogue: qt-def-non-compact-theory. -/
def unitTQFTComplex {n : ℕ} {C : OrientedBordismCategory.{0} n} (S : DisjointUnionMonoidal C) :
    NonCompactTQFT ℂ S :=
  unitTQFT ℂ S

end Unit

section SelfBrane

open GradedLinearQuiver Quiver

variable {k : Type u} [CommRing k] {A : Type u} [Ring A] [Algebra k A]

/-- The left action `φ ↦ a φ(-)` of `A` on `Hom_k(A, A)`. -/
abbrev selfL : A →ₗ[k] (A →ₗ[k] A) →ₗ[k] (A →ₗ[k] A) :=
  cobarLeft (k := k) (A := A) (B := A) (C := A)

/-- The right action `φ ↦ φ(a -)` of `A` on `Hom_k(A, A)`. -/
abbrev selfR : A →ₗ[k] (A →ₗ[k] A) →ₗ[k] (A →ₗ[k] A) :=
  cobarRight (k := k) (A := A) (B := A) (C := A)

theorem selfL_apply (a : A) (φ : A →ₗ[k] A) (x : A) : selfL a φ x = a * φ x := rfl
theorem selfR_apply (a : A) (φ : A →ₗ[k] A) (x : A) : selfR a φ x = φ (a * x) := rfl

/-- The Leibniz rule `δ(g ∘ f) = δg ∘ f + (-1)^q g ∘ δf` of Yoneda composition in `B_A(A; A)`,
evaluated. -/
theorem yonedaComp_leibniz_apply {p q : ℕ} (f : MultilinearMap k (fun _ : Fin p => A) (A →ₗ[k] A))
    (g : MultilinearMap k (fun _ : Fin q => A) (A →ₗ[k] A)) (a : Fin (q + p + 1) → A) (x : A)
    (H : q + 1 + p = q + p + 1) :
    hochschildMap selfL selfR (q + p) (yonedaComp f g) a x =
      yonedaComp f (hochschildMap selfL selfR q g) (fun i => a (finCongr H i)) x +
        (-1 : ℤ) ^ q • yonedaComp (hochschildMap selfL selfR p f) g a x := by
  rw [show (fun i => a (finCongr H i)) = a ∘ Fin.cast H from rfl]
  rw [hochschildMap_apply, yonedaComp_apply, yonedaComp_apply, hochschildMap_apply,
    hochschildMap_apply]
  simp only [hochschildCoboundary, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, yonedaComp_apply, selfL_apply, selfR_apply, Fin.sum_univ_add]
  have e0 : a 0 = (a ∘ Fin.cast (by omega)) (Fin.castAdd p (0 : Fin (q + 1))) := by
    simp only [Function.comp_apply]; congr 1
  have e1 : (fun i => Fin.tail a (Fin.castAdd p i)) =
      Fin.tail (fun i => (a ∘ Fin.cast (by omega)) (Fin.castAdd p i)) := by
    funext i; simp only [Fin.tail, Function.comp_apply]; congr 1
  have e2 : (fun j => Fin.tail a (Fin.natAdd q j)) =
      (fun j => (a ∘ Fin.cast (by omega)) (Fin.natAdd (q + 1) j)) := by
    funext j; simp only [Fin.tail, Function.comp_apply]; congr 1; ext; simp; omega
  have e3 : ∀ x1 : Fin q, (fun i => (Fin.castAdd p x1).castSucc.contractNth (· * ·) a
      (Fin.castAdd p i)) = x1.castSucc.contractNth (· * ·)
        (fun i => (a ∘ Fin.cast (by omega)) (Fin.castAdd p i)) := by
    intro x1; funext i
    simp only [Fin.contractNth, Function.comp_apply, Fin.val_castAdd, Fin.val_castSucc]
    split_ifs <;> first | omega | rfl
  have e4 : ∀ x1 : Fin q, (fun j => (Fin.castAdd p x1).castSucc.contractNth (· * ·) a
      (Fin.natAdd q j)) = (fun j => (a ∘ Fin.cast (by omega)) (Fin.natAdd (q + 1) j)) := by
    intro x1; funext j
    simp only [Fin.contractNth, Function.comp_apply, Fin.val_castAdd, Fin.val_castSucc,
      Fin.val_natAdd]
    split_ifs <;> first | omega | (congr 1; ext; simp; omega)
  have e5 : ∀ x1 : Fin p, (fun i => (Fin.natAdd q x1).castSucc.contractNth (· * ·) a
      (Fin.castAdd p i)) = (fun i => a (Fin.castAdd (p + 1) i)) := by
    intro x1; funext i
    simp only [Fin.contractNth, Fin.val_castAdd, Fin.val_castSucc, Fin.val_natAdd]
    split_ifs <;> first | omega | rfl
  have e6 : ∀ x1 : Fin p, (fun j => (Fin.natAdd q x1).castSucc.contractNth (· * ·) a
      (Fin.natAdd q j)) = x1.castSucc.contractNth (· * ·) (fun j => a (Fin.natAdd q j)) := by
    intro x1; funext j
    simp only [Fin.contractNth, Fin.val_castSucc, Fin.val_natAdd]
    split_ifs <;> first | omega | rfl
  have e7 : (fun i => Fin.init a (Fin.castAdd p i)) = (fun i => a (Fin.castAdd (p + 1) i)) := by
    funext i; simp only [Fin.init]; congr 1
  have e8 : (fun j => Fin.init a (Fin.natAdd q j)) = Fin.init (fun j => a (Fin.natAdd q j)) := by
    funext j; simp only [Fin.init]; congr 1
  have e9 : a (Fin.last (q + p)) = a (Fin.natAdd q (Fin.last p)) := by congr 1
  have e10 : Fin.init (fun i => (a ∘ Fin.cast (by omega)) (Fin.castAdd p i)) =
      (fun i => a (Fin.castAdd (p + 1) i)) := by
    funext i; simp only [Fin.init, Function.comp_apply]; congr 1
  have e11 : (a ∘ Fin.cast (by omega)) (Fin.castAdd p (Fin.last q)) =
      a (Fin.natAdd q (0 : Fin (p + 1))) := by
    simp only [Function.comp_apply]; congr 1
  have e12 : (fun j => (a ∘ Fin.cast (by omega)) (Fin.natAdd (q + 1) j)) =
      Fin.tail (fun j => a (Fin.natAdd q j)) := by
    funext j; simp only [Fin.tail, Function.comp_apply]; congr 1; ext; simp; omega
  simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, ← e0, map_add, map_sum, map_zsmul,
    Fin.val_castAdd, Fin.val_natAdd]
  have hS : ∀ s : Fin p → A, ∑ i : Fin p, (-1 : ℤ) ^ (q + (i : ℕ) + 1) • s i =
      (-1) ^ q • ∑ i : Fin p, (-1 : ℤ) ^ ((i : ℕ) + 1) • s i := fun s => by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, ← pow_add, add_assoc]
  rw [hS]
  module

/-- Associativity of Yoneda composition, evaluated. -/
theorem yonedaComp_assoc_apply {p q r : ℕ} (f : MultilinearMap k (fun _ : Fin p => A) (A →ₗ[k] A))
    (g : MultilinearMap k (fun _ : Fin q => A) (A →ₗ[k] A))
    (h : MultilinearMap k (fun _ : Fin r => A) (A →ₗ[k] A)) (a : Fin (r + (q + p)) → A)
    (H : r + q + p = r + (q + p)) :
    yonedaComp (yonedaComp f g) h a =
      yonedaComp f (yonedaComp g h) (fun i => a (finCongr H i)) := by
  simp only [yonedaComp_apply, LinearMap.comp_assoc, finCongr_apply]
  congr 3; funext i; congr 1; ext; simp; omega

/-- Yoneda composition as a bilinear map. -/
def yonedaBil (p q : ℕ) : MultilinearMap k (fun _ : Fin p => A) (A →ₗ[k] A) →ₗ[k]
    MultilinearMap k (fun _ : Fin q => A) (A →ₗ[k] A) →ₗ[k]
      MultilinearMap k (fun _ : Fin (q + p) => A) (A →ₗ[k] A) :=
  LinearMap.mk₂ k (fun f g => yonedaComp f g)
    (fun f f' g => by ext a x; simp [yonedaComp_apply])
    (fun c f g => by ext a x; simp [yonedaComp_apply])
    (fun f g g' => by ext a x; simp [yonedaComp_apply])
    (fun c f g => by ext a x; simp [yonedaComp_apply])

variable (k A) in
/-- The cobar complex `B_A(A; A)` of the space-filling brane (`Ω(Y) = Ω(X) = A`). -/
abbrev selfCobar : CobarComplex k A A A := cobarComplex k A A A

variable (k A) in
/-- The morphisms `⊕ₙ B_A(A; A)ⁿ` of `B̂` between two space-filling branes. -/
abbrev selfH : Type u := DirectSum ℤ fun n => (selfCobar k A).complex.X n

variable (k A) in
/-- The inclusion of the `p`-cochains into `⊕ₙ B_A(A; A)ⁿ`. -/
def selfLof (p : ℕ) : MultilinearMap k (fun _ : Fin p => A) (A →ₗ[k] A) →ₗ[k] selfH k A :=
  DirectSum.lof k ℤ (fun n => (selfCobar k A).complex.X n) (p : ℤ)

/-- Transport of `selfLof` along an equality of degrees. -/
theorem selfLof_cast {m m' : ℕ} (h : m = m')
    (x : MultilinearMap k (fun _ : Fin m => A) (A →ₗ[k] A)) :
    selfLof k A m x = selfLof k A m' (x.domDomCongr (finCongr h)) := by
  subst h; congr 1

variable (k A) in
/-- The total cobar differential on `⊕ₙ B_A(A; A)ⁿ`. -/
def selfD : selfH k A →ₗ[k] selfH k A :=
  DirectSum.toModule k ℤ _ fun n =>
    DirectSum.lof k ℤ (fun n => (selfCobar k A).complex.X n) (n + 1) ∘ₗ
      ((selfCobar k A).complex.d n (n + 1)).hom

theorem selfD_lof (n : ℤ) (x : (selfCobar k A).complex.X n) :
    selfD k A (DirectSum.lof k ℤ _ n x) = DirectSum.lof k ℤ (fun n => (selfCobar k A).complex.X n)
      (n + 1) (((selfCobar k A).complex.d n (n + 1)).hom x) := by
  rw [selfD, DirectSum.toModule_lof, LinearMap.comp_apply]

theorem selfD_selfLof (p : ℕ) (f : MultilinearMap k (fun _ : Fin p => A) (A →ₗ[k] A)) :
    selfD k A (selfLof k A p f) = selfLof k A (p + 1) (hochschildMap selfL selfR p f) := by
  have hd : (selfCobar k A).complex.d (p : ℤ) ((p + 1 : ℕ) : ℤ) =
      ModuleCat.ofHom (hochschildMap selfL selfR p) := CochainComplex.of_d _ _ (p : ℤ)
  refine (selfD_lof _ _).trans ?_
  change DirectSum.lof k ℤ (fun n => (selfCobar k A).complex.X n) ((p + 1 : ℕ) : ℤ)
    (((selfCobar k A).complex.d (p : ℤ) ((p + 1 : ℕ) : ℤ)).hom f) = _
  rw [hd]
  rfl

variable (k A) in
/-- The signed Yoneda product `(f, g) ↦ ε(p, q) • (g ∘ f)` of a `p`- and a `q`-cochain. -/
def selfYoneda (p q : ℕ) : MultilinearMap k (fun _ : Fin p => A) (A →ₗ[k] A) →ₗ[k]
    MultilinearMap k (fun _ : Fin q => A) (A →ₗ[k] A) →ₗ[k] selfH k A :=
  (yonedaBil p q).compr₂ ((ptε p q : ℤ) • selfLof k A (q + p))

theorem selfYoneda_apply (p q : ℕ) (f : MultilinearMap k (fun _ : Fin p => A) (A →ₗ[k] A))
    (g : MultilinearMap k (fun _ : Fin q => A) (A →ₗ[k] A)) :
    selfYoneda k A p q f g = (ptε p q : ℤ) • selfLof k A (q + p) (yonedaComp f g) := rfl

variable (k A) in
/-- Components of the signed Yoneda product (zero in negative degrees). -/
def selfY : ∀ p q : ℤ, (selfCobar k A).complex.X p →ₗ[k] (selfCobar k A).complex.X q →ₗ[k]
    selfH k A
  | Int.ofNat p, Int.ofNat q => selfYoneda k A p q
  | _, _ => 0

variable (k A) in
/-- The signed Yoneda product on `⊕ₙ B_A(A; A)ⁿ`. -/
def selfm : selfH k A →ₗ[k] selfH k A →ₗ[k] selfH k A :=
  DirectSum.toModule k ℤ _ fun p =>
    (DirectSum.toModule k ℤ _ fun q => (selfY k A p q).flip).flip

theorem selfm_lof (p q : ℤ) (x : (selfCobar k A).complex.X p) (y : (selfCobar k A).complex.X q) :
    selfm k A (DirectSum.lof k ℤ _ p x) (DirectSum.lof k ℤ _ q y) = selfY k A p q x y := by
  simp [selfm, DirectSum.toModule_lof, LinearMap.flip_apply]

theorem selfm_selfLof (p q : ℕ) (f : MultilinearMap k (fun _ : Fin p => A) (A →ₗ[k] A))
    (g : MultilinearMap k (fun _ : Fin q => A) (A →ₗ[k] A)) :
    selfm k A (selfLof k A p f) (selfLof k A q g) =
      (ptε p q : ℤ) • selfLof k A (q + p) (yonedaComp f g) :=
  selfm_lof _ _ _ _

variable (k A) in
/-- The degree-`n` part of `⊕ₙ B_A(A; A)ⁿ`. -/
abbrev selfDeg (n : ℤ) : Submodule k (selfH k A) :=
  LinearMap.range (DirectSum.lof k ℤ (fun n => (selfCobar k A).complex.X n) n)

/-- A homogeneous element is `0` or a cochain `selfLof p f`. -/
theorem eq_zero_or_eq_selfLof {n : ℤ} {y : selfH k A} (hy : y ∈ selfDeg k A n) :
    y = 0 ∨ ∃ (p : ℕ) (f : MultilinearMap k (fun _ : Fin p => A) (A →ₗ[k] A)),
      n = p ∧ y = selfLof k A p f := by
  obtain ⟨x, rfl⟩ := hy
  match n, x with
  | Int.negSucc _, x =>
    left
    rw [show x = 0 from Subsingleton.elim (α := PUnit.{u + 1}) _ _, map_zero]
  | Int.ofNat p, x => exact Or.inr ⟨p, x, rfl, rfl⟩

theorem selfD_selfD {n : ℤ} {y : selfH k A} (hy : y ∈ selfDeg k A n) :
    selfD k A (selfD k A y) = 0 := by
  rcases eq_zero_or_eq_selfLof hy with rfl | ⟨p, f, rfl, rfl⟩
  · simp
  rw [selfD_selfLof, selfD_selfLof, hochschildMap_hochschildMap isBimodule_cobar, map_zero]

theorem ptε_leibniz_self (p q : ℕ) :
    (ptε p q : ℤ) + (((p : ℤ) - 1).negOnePow : ℤ) * (ptε p (q + 1) : ℤ) = 0 ∧
    (ptε p q : ℤ) * (-1) ^ q + (ptε (p + 1) q : ℤ) = 0 := by
  simp only [ptε, Int.coe_negOnePow_natCast, Int.negOnePow_sub,
    Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one, neg_one_pow_eq_ite,
    Nat.even_mul, Nat.even_add_one]
  by_cases hp : Even p <;> by_cases hq : Even q <;> simp [hp, hq]

theorem selfLeibniz {n n' : ℤ} {y y' : selfH k A} (hy : y ∈ selfDeg k A n)
    (hy' : y' ∈ selfDeg k A n') :
    selfD k A (selfm k A y y') + selfm k A (selfD k A y) y' +
      ((n - 1).negOnePow : ℤ) • selfm k A y (selfD k A y') = 0 := by
  rcases eq_zero_or_eq_selfLof hy with rfl | ⟨p, f, rfl, rfl⟩
  · simp
  rcases eq_zero_or_eq_selfLof hy' with rfl | ⟨q, g, rfl, rfl⟩
  · simp
  have H : q + 1 + p = q + p + 1 := by omega
  rw [selfD_selfLof, selfD_selfLof, selfm_selfLof, selfm_selfLof, selfm_selfLof, map_zsmul,
    selfD_selfLof, selfLof_cast H]
  change _ + (ptε (p + 1) q : ℤ) • selfLof k A (q + p + 1) _ + _ = _
  simp only [← map_zsmul, smul_smul, ← map_add]
  refine (congrArg _ ?_).trans (map_zero _)
  ext a x
  obtain ⟨h1, h2⟩ := ptε_leibniz_self p q
  simp only [MultilinearMap.add_apply, MultilinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.smul_apply, MultilinearMap.domDomCongr_apply, MultilinearMap.zero_apply,
    LinearMap.zero_apply, yonedaComp_leibniz_apply _ _ _ _ H]
  generalize yonedaComp f (hochschildMap selfL selfR q g) (fun i => a (finCongr H i)) x = Y1
  generalize yonedaComp (hochschildMap selfL selfR p f) g a x = Y2
  linear_combination (norm := module) h1 • Y1 + h2 • Y2

theorem selfAssoc {n n' n'' : ℤ} {y y' y'' : selfH k A} (hy : y ∈ selfDeg k A n)
    (hy' : y' ∈ selfDeg k A n') (hy'' : y'' ∈ selfDeg k A n'') :
    selfm k A (selfm k A y y') y'' + ((n - 1).negOnePow : ℤ) • selfm k A y (selfm k A y' y'') =
      0 := by
  rcases eq_zero_or_eq_selfLof hy with rfl | ⟨p, f, rfl, rfl⟩
  · simp
  rcases eq_zero_or_eq_selfLof hy' with rfl | ⟨q, g, rfl, rfl⟩
  · simp
  rcases eq_zero_or_eq_selfLof hy'' with rfl | ⟨r, h, rfl, rfl⟩
  · simp
  have H : r + q + p = r + (q + p) := by omega
  simp only [selfm_selfLof, map_zsmul, LinearMap.smul_apply]
  rw [selfLof_cast H]
  simp only [← map_zsmul, ← map_add, smul_smul]
  refine (congrArg _ ?_).trans (map_zero _)
  ext a x
  have h1 := ptε_assoc p q r
  simp only [MultilinearMap.add_apply, MultilinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.smul_apply, MultilinearMap.domDomCongr_apply, MultilinearMap.zero_apply,
    LinearMap.zero_apply, yonedaComp_assoc_apply _ _ _ _ H]
  generalize yonedaComp f (yonedaComp g h) (fun i => a (finCongr H i)) x = Y
  linear_combination (norm := module) h1 • Y

variable {Obj : Type u}

variable (k A Obj) in
/-- The graded quiver of `B̂` with every object the space-filling brane. -/
abbrev selfQ : GradedLinearQuiver.{u, u} k :=
  cobarQuiver (A := A) (B := fun _ : Obj => A) (fun _ _ => selfCobar k A)

/-- The morphism of an arrow of `selfQ`. -/
def selfVal {Y Z : (selfQ k A Obj).Obj} (e : Y ⟶ Z) : selfH k A := e.2.1

/-- The morphisms of a tuple, first to last. -/
def selfVals {Y : (selfQ k A Obj).Obj} : ∀ {Z : (selfQ k A Obj).Obj}, Path Y Z → List (selfH k A)
  | _, .nil => []
  | _, .cons p e => selfVals p ++ [selfVal e]

/-- `[a] ↦ μ¹ a`, `[a, b] ↦ μ²(b, a)`, all other lists `↦ 0`. -/
def selfG : List (selfH k A) → selfH k A
  | [a] => selfD k A a
  | [a, b] => selfm k A a b
  | _ => 0

@[simp] theorem selfG_nil : selfG ([] : List (selfH k A)) = 0 := rfl
@[simp] theorem selfG_one (a : selfH k A) : selfG [a] = selfD k A a := rfl
@[simp] theorem selfG_two (a b : selfH k A) : selfG [a, b] = selfm k A a b := rfl
@[simp] theorem selfG_three (a b c : selfH k A) (l : List (selfH k A)) :
    selfG (a :: b :: c :: l) = 0 := rfl

theorem selfVal_mem {Y Z : (selfQ k A Obj).Obj} (e : Y ⟶ Z) : selfVal e ∈ selfDeg k A e.1 := e.2.2

theorem selfVals_comp {Y Z : (selfQ k A Obj).Obj} (p : Path Y Z) :
    ∀ {W : (selfQ k A Obj).Obj} (q : Path Z W),
    selfVals (p.comp q) = selfVals p ++ selfVals q
  | _, .nil => by simp [selfVals]
  | _, .cons q e => by simp [selfVals, selfVals_comp p q]

theorem length_selfVals {Y : (selfQ k A Obj).Obj} :
    ∀ {Z : (selfQ k A Obj).Obj} (p : Path Y Z), (selfVals p).length = p.length
  | _, .nil => rfl
  | _, .cons p e => by simp [selfVals, length_selfVals p]

theorem selfG_of_length (l : List (selfH k A)) (h1 : l.length ≠ 1) (h2 : l.length ≠ 2) :
    selfG l = 0 := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp_all [selfG]

theorem selfG_add (l₁ l₂ : List (selfH k A)) (x y : selfH k A) :
    selfG (l₁ ++ (x + y) :: l₂) = selfG (l₁ ++ x :: l₂) + selfG (l₁ ++ y :: l₂) := by
  rcases l₁ with _ | ⟨a, _ | ⟨b, l₁⟩⟩ <;> rcases l₂ with _ | ⟨c, _ | ⟨d, l₂⟩⟩ <;>
    simp [selfG]

theorem selfG_smul (l₁ l₂ : List (selfH k A)) (c : k) (x : selfH k A) :
    selfG (l₁ ++ (c • x) :: l₂) = c • selfG (l₁ ++ x :: l₂) := by
  rcases l₁ with _ | ⟨a, _ | ⟨b, l₁⟩⟩ <;> rcases l₂ with _ | ⟨d, _ | ⟨e, l₂⟩⟩ <;>
    simp [selfG]

theorem selfMem_splits {Y : (selfQ k A Obj).Obj} : ∀ {Z : (selfQ k A Obj).Obj} (t : Path Y Z),
    ∀ a ∈ splits t, a.2.1.length + a.2.2.length = t.length
  | _, .nil => by simp [splits]
  | _, .cons t e => by
    intro a ha
    simp only [splits, List.mem_append, List.mem_map, List.mem_singleton] at ha
    rcases ha with ⟨b, hb, rfl⟩ | rfl
    · simp [← selfMem_splits t b hb, Nat.add_assoc]
    · simp

theorem selfMem_of_eq {Y Z : (selfQ k A Obj).Obj} {m n : ℤ} {y : (selfQ k A Obj).Hom Y Z}
    (h : m = n)
    (hy : y ∈ (selfQ k A Obj).homDeg Y Z n) : y ∈ (selfQ k A Obj).homDeg Y Z m := h ▸ hy

theorem selfμ_mem {Y Z : (selfQ k A Obj).Obj} (p : Path Y Z) :
    (selfG (selfVals p) : (selfQ k A Obj).Hom Y Z) ∈
      (selfQ k A Obj).homDeg Y Z (pathDeg p + 2 - p.length) := by
  rcases p with _ | ⟨_ | ⟨_ | ⟨p, z⟩, ⟨n, a, ha⟩⟩, ⟨n', b, hb⟩⟩
  · exact zero_mem _
  · obtain ⟨x, rfl⟩ := hb
    refine selfMem_of_eq (n := n' + 1) (by simp [pathDeg]; ring) ?_
    exact ⟨_, (selfD_lof (k := k) (A := A) n' x).symm⟩
  · obtain ⟨x, rfl⟩ := ha
    obtain ⟨x', rfl⟩ := hb
    refine selfMem_of_eq (n := n + n') (by simp [pathDeg]) ?_
    show selfm k A (DirectSum.lof k ℤ (fun n => (selfCobar k A).complex.X n) n x)
      (DirectSum.lof k ℤ (fun n => (selfCobar k A).complex.X n) n' x') ∈ selfDeg k A _
    rw [selfm_lof (k := k) (A := A) n n' x x']
    rcases n with p | p <;> rcases n' with q | q
    · rw [show Int.ofNat p + Int.ofNat q = ((q + p : ℕ) : ℤ) by simp; omega]
      change selfYoneda k A p q x x' ∈ selfDeg k A _
      rw [selfYoneda_apply (k := k) (A := A) p q x x']
      exact Submodule.smul_of_tower_mem _ _ (LinearMap.mem_range_self _ _)
    all_goals exact zero_mem _
  · rw [selfG_of_length _ (by simp [selfVals, length_selfVals])
      (by simp [selfVals, length_selfVals])]
    exact zero_mem _

theorem selfRel1 {n : ℤ} {c : selfH k A} (hc : c ∈ selfDeg k A n) :
    (1 : ℤ) • selfG [0, c] + (1 : ℤ) • selfD k A (selfG [c]) +
      ((n - 1).negOnePow : ℤ) • selfG ([c] ++ [0])
      = 0 := by
  simp [selfD_selfD hc]

theorem selfRel2 {n n' : ℤ} {b c : selfH k A} (hb : b ∈ selfDeg k A n) (hc : c ∈ selfDeg k A n') :
    (1 : ℤ) • selfG (0 :: ([b] ++ [c])) + ((1 : ℤ) • selfG [selfG [b], c] +
      (1 : ℤ) • selfD k A (selfG ([b] ++ [c]))) + (((n - 1).negOnePow : ℤ) • selfG ([b] ++ [0, c]) +
      ((n - 1).negOnePow : ℤ) • selfG ([b] ++ [selfG [c]]) +
      ((n + n' - 2).negOnePow : ℤ) • selfG ([b] ++ ([c] ++ [0]))) = 0 := by
  simp only [List.singleton_append, List.cons_append, List.nil_append, selfG_two, selfG_one,
    selfG_three, map_zero, LinearMap.zero_apply, smul_zero, one_smul, zero_add, add_zero]
  rw [← selfLeibniz hb hc]
  abel

theorem selfRel3 {n n' n'' : ℤ} {a b c : selfH k A} (ha : a ∈ selfDeg k A n)
    (hb : b ∈ selfDeg k A n')
    (hc : c ∈ selfDeg k A n'') :
    (1 : ℤ) • selfG (0 :: ([a] ++ ([b] ++ [c]))) + ((1 : ℤ) • selfG (selfG [a] :: ([b] ++ [c])) +
      ((1 : ℤ) • selfG [selfG ([a] ++ [b]), c] +
        (1 : ℤ) • selfD k A (selfG ([a] ++ ([b] ++ [c]))))) +
      (((n - 1).negOnePow : ℤ) • selfG ([a] ++ 0 :: ([b] ++ [c])) +
        (((n - 1).negOnePow : ℤ) • selfG ([a] ++ [selfG [b], c]) +
          ((n - 1).negOnePow : ℤ) • selfG ([a] ++ [selfG ([b] ++ [c])])) +
        (((n + n' - 2).negOnePow : ℤ) • selfG ([a] ++ ([b] ++ [0, c])) +
          ((n + n' - 2).negOnePow : ℤ) • selfG ([a] ++ ([b] ++ [selfG [c]])) +
          ((n + n' + n'' - 3).negOnePow : ℤ) • selfG ([a] ++ ([b] ++ ([c] ++ [0]))))) = 0 := by
  simp only [List.singleton_append, List.cons_append, List.nil_append, selfG_two, selfG_one,
    selfG_three, map_zero, LinearMap.zero_apply, smul_zero, one_smul, zero_add, add_zero]
  exact selfAssoc ha hb hc

theorem selfμ_relation {Y Z : (selfQ k A Obj).Obj} (t : Path Y Z) :
    insertionSum (M := (selfQ k A Obj).Hom Y Z) (fun q => ⟨_, selfG (selfVals q), selfμ_mem q⟩)
      (fun p => selfG (selfVals p)) t = 0 := by
  by_cases h3 : t.length ≤ 3
  · rcases t with _ | ⟨_ | ⟨_ | ⟨_ | ⟨p, w⟩, ⟨n, a, ha⟩⟩, ⟨n', b, hb⟩⟩, ⟨n'', c, hc⟩⟩
    · simp [insertionSum, splits, selfVals, selfVal]
      exact smul_zero (M := ℤ) (A := selfH k A) _
    · simp [insertionSum, splits, selfVals, selfVal, pathDeg, List.append_assoc]
      exact selfRel1 hc
    · simp [insertionSum, splits, selfVals, selfVal, pathDeg, List.append_assoc]
      exact selfRel2 hb hc
    · simp [insertionSum, splits, selfVals, selfVal, pathDeg, List.append_assoc]
      exact selfRel3 ha hb hc
    · simp only [Path.length_cons] at h3; omega
  · refine List.sum_eq_zero fun _ hx => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    refine List.sum_eq_zero fun _ hy => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    have la := selfMem_splits t a ha
    have lb := selfMem_splits a.2.2 b hb
    refine smul_eq_zero_of_right _ ?_
    show selfG (selfVals ((a.2.1.cons _).comp b.2.2)) = 0
    rw [selfVals_comp, selfVals]
    by_cases hq : b.2.1.length = 1 ∨ b.2.1.length = 2
    · exact selfG_of_length _ (by simp [length_selfVals]; omega) (by simp [length_selfVals]; omega)
    · have hx : selfG (selfVals b.2.1) = 0 :=
        selfG_of_length _ (by rw [length_selfVals]; omega) (by rw [length_selfVals]; omega)
      show selfG (selfVals a.2.1 ++ [selfG (selfVals b.2.1)] ++ selfVals b.2.2) = 0
      rw [hx, List.append_assoc, List.singleton_append]
      simpa using selfG_smul (selfVals a.2.1) (selfVals b.2.2) (0 : k) 0

/-- The dg (hence A∞) structure of `B̂` on space-filling branes: `μ¹` the cobar differential,
`μ²` the signed Yoneda product, `μ^d = 0` for `d ≥ 3`. -/
def selfAInfinity : AInfinityCategory (selfQ k A Obj) where
  μ p := selfG (selfVals p)
  μ_mem := selfμ_mem
  μ_nil _ := rfl
  μ_add p f g s := by
    simp only [selfVals_comp, selfVals, List.append_assoc, List.singleton_append]
    exact selfG_add _ _ _ _
  μ_smul p c f s := by
    simp only [selfVals_comp, selfVals, List.append_assoc, List.singleton_append]
    exact selfG_smul _ _ _ _
  relation := selfμ_relation

variable (k A Obj) in
/-- `B̂` on a type `Obj` of branes, each the space-filling brane `Y = X` (`Ω(Y) = Ω(X) = A`, any
`k`-algebra): morphisms the cobar complexes `B_A(A; A)`, `μ¹` the cobar differential, `μ²` Yoneda
composition with the sign `ε(p, q) = (-1)^{p (q + 1)}` (Leibniz: `yonedaComp_leibniz_apply`,
associativity: `yonedaComp_assoc_apply`), `μ^d = 0` for `d ≥ 3`. -/
def yonedaSelf : YonedaAInfinityCategory (k := k) A (fun _ : Obj => A) where
  cobar _ _ := selfCobar k A
  toAInfinityCategory := selfAInfinity
  isDG p hp := selfG_of_length _ (by rw [length_selfVals]; omega) (by rw [length_selfVals]; omega)
  mu1_eq _ _ n x := selfD_lof n x
  ε := ptε
  mu2_eq _ _ _ p q f g := selfm_lof (p : ℤ) (q : ℤ) f g

/-- Model of `YonedaAInfinityCategory`: `B̂` over `ℚ` for the non-commutative algebra
`A = M₂(ℚ)` (standing in for `Ω(X)`, Moore–Segal §6.2, p. 42) with two objects, both the
space-filling brane: morphisms `B_A(A; A)` (`n`-cochains `Aⁿ → Hom_ℚ(A, A)`), `μ¹` the cobar
differential, `μ²` the signed Yoneda composition `g ∘ f`, which feeds the first `q` arguments to
`g` and the last `p` to `f`. -/
def yonedaAInfinityMatrix : YonedaAInfinityCategory (k := ℚ) (Matrix (Fin 2) (Fin 2) ℚ)
    (fun _ : Fin 2 => Matrix (Fin 2) (Fin 2) ℚ) :=
  yonedaSelf ℚ _ _

end SelfBrane

end QT.Witnesses.AlgebraicTopology.TQFT.OpenClosed.NonCompact
