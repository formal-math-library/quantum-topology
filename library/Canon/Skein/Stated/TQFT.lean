import Canon.Skein.Stated.Comodule
import Canon.Topology.Knot.ColoredJones.Quantum
import Mathlib.Algebra.DirectSum.Module
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PiTensorProduct

noncomputable section

open Set unitInterval CategoryTheory MonoidalCategory TensorProduct LaurentPolynomial
open scoped Manifold

universe w₁ w₂ w₃ w₄

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 2)]

variable (𝓝) in
/-- A punctured bordered surface with indexed boundary: `PuncturedBorderedSurfaceCat` at the fixed
model `𝓝` (so that `⊔` stays on one model), every edge along the boundary orientation of `o`.
The orientation `o` is a smooth orientation of the thickening, so the carrier stores, beside its
charts, its smooth structure and its second countability; that the fixed model is
finite-dimensional of dimension `2` is a hypothesis of the structure.
See more: costantino-le-stated-skein, §5.3, p. 50 (the category Cob1,1).
Catalogue: qt-def-cobordism-category-of-bordered-surfaces-source-category-of-a. -/
structure IndexedSurface where
  /-- The carrier. -/
  F : Type
  [top : TopologicalSpace F]
  [charted : ChartedSpace H F]
  [isManifold : IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
  [secondCountable : SecondCountableTopology F]
  /-- The marked surface. -/
  S : ArcMarkedSurface 𝓝 F
  /-- The orientation. -/
  o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)
  /-- Each edge runs along the boundary orientation of `o` (CL's edges are unoriented). -/
  isPositive : S.IsPositive o
  /-- The left and right edges. -/
  ib : S.IndexedBoundary

attribute [instance] IndexedSurface.top IndexedSurface.charted IndexedSurface.isManifold
  IndexedSurface.secondCountable

namespace IndexedSurface

/-- `Σ ≅ Σ'`: an orientation-preserving homeomorphism carrying `e^L_i`, `e^R_j` into `e'^L_i`,
`e'^R_j`.
See more: costantino-le-stated-skein, §5.3, p. 50 (the category Cob1,1).
Catalogue: qt-def-cobordism-category-of-bordered-surfaces-source-category-of-a. -/
def IsHomeomorphic (X Y : IndexedSurface 𝓝) : Prop :=
  ∃ (hL : X.ib.nLeft = Y.ib.nLeft) (hR : X.ib.nRight = Y.ib.nRight)
    (e : X.S.Embedding Y.S X.o Y.o), Function.Surjective e.toFun ∧
      ∀ x, e.target (X.ib.edges x) = Y.ib.edges (Sum.map (Fin.cast hL) (Fin.cast hR) x)

/-- `Z = X ∪ Y`: `e^R_i(X)` glued to `e^L_i(Y)`; the left edges of `Z` are those of `X`, the right
edges those of `Y`.
See more: costantino-le-stated-skein, §5.3, p. 50 (the category Cob1,1).
Catalogue: qt-def-cobordism-category-of-bordered-surfaces-source-category-of-a. -/
def IsComposite (X Y Z : IndexedSurface 𝓝) (h : X.ib.nRight = Y.ib.nLeft)
    (hL : Z.ib.nLeft = X.ib.nLeft) (hR : Z.ib.nRight = Y.ib.nRight) : Prop :=
  ∃ π : C(X.F ⊕ Y.F, Z.F), (X.S.sum Y.S).IsGluing (fun i => (.inl (X.ib.edges (.inr i)),
      .inr (Y.ib.edges (.inl (Fin.cast h i))))) Z.S (X.o.sum Y.o) Z.o π ∧
    (∀ i t, Z.S.edge (Z.ib.edges (.inl i)) t =
      π (.inl (X.S.edge (X.ib.edges (.inl (Fin.cast hL i))) t))) ∧
    ∀ j t, Z.S.edge (Z.ib.edges (.inr j)) t =
      π (.inr (Y.S.edge (Y.ib.edges (.inr (Fin.cast hR j))) t))

/-- `X ⊔ Y`, edges reordered `e₁, …, e_n, e'₁, …, e'_{n'}` on each side.
See more: costantino-le-stated-skein, §5.3, p. 50 (the category Cob1,1).
Catalogue: qt-def-cobordism-category-of-bordered-surfaces-source-category-of-a. -/
def sum (X Y : IndexedSurface 𝓝) : IndexedSurface 𝓝 where
  F := X.F ⊕ Y.F
  S := X.S.sum Y.S
  o := X.o.sum Y.o
  isPositive := by
    have := X.S.t2Space
    have := Y.S.t2Space
    rintro (a | a)
    · obtain ⟨T, hT, hTo, hTc, hTe⟩ := X.isPositive a
      refine ⟨((⟨Sum.inl, continuous_inl⟩ : C(X.F, X.F ⊕ Y.F)).prodMap
        (ContinuousMap.id _)).comp T,
        (Topology.IsEmbedding.inl.prodMap .id).comp hT, ?_,
        fun p q => ⟨(hTc p q).1, fun h₁ h₂ => congrArg Sum.inl ((hTc p q).2 h₁ h₂)⟩,
        fun t => congrArg Sum.inl (hTe t)⟩
      rw [ContinuousMap.comp_assoc]
      exact ManifoldOrientation.inl_comp_mem_orientedCharts_sum Y.o hTo
    · obtain ⟨T, hT, hTo, hTc, hTe⟩ := Y.isPositive a
      refine ⟨((⟨Sum.inr, continuous_inr⟩ : C(Y.F, X.F ⊕ Y.F)).prodMap
        (ContinuousMap.id _)).comp T,
        (Topology.IsEmbedding.inr.prodMap .id).comp hT, ?_,
        fun p q => ⟨(hTc p q).1, fun h₁ h₂ => congrArg Sum.inr ((hTc p q).2 h₁ h₂)⟩,
        fun t => congrArg Sum.inr (hTe t)⟩
      rw [ContinuousMap.comp_assoc]
      exact ManifoldOrientation.inr_comp_mem_orientedCharts_sum X.o hTo
  ib := ⟨X.ib.nLeft + Y.ib.nLeft, X.ib.nRight + Y.ib.nRight,
    ((finSumFinEquiv.symm.sumCongr finSumFinEquiv.symm).trans
      (Equiv.sumSumSumComm _ _ _ _)).trans (X.ib.edges.sumCongr Y.ib.edges)⟩

/-- `X` with its right edges renumbered by `τ`: the old `e^R_j` is the new `e^R_{τ j}`.
See more: costantino-le-stated-skein, §5.3, p. 50 (the category Cob1,1).
Catalogue: qt-def-cobordism-category-of-bordered-surfaces-source-category-of-a. -/
def reindexRight (X : IndexedSurface 𝓝) {m : ℕ} (τ : Fin X.ib.nRight ≃ Fin m) :
    IndexedSurface 𝓝 where
  F := X.F
  S := X.S
  o := X.o
  isPositive := X.isPositive
  ib := ⟨X.ib.nLeft, m, ((Equiv.refl _).sumCongr τ.symm).trans X.ib.edges⟩

end IndexedSurface

variable (𝓝) in
/-- `Cob₁,₁` realised on the symmetric monoidal `C`: objects `ℕ`; `X ↦ toHom X : e^L → e^R` onto,
equal exactly on homeomorphic surfaces, gluing to composition, `⊔` to `⊗` through
`μ : k ⊗ l ≅ k + l` and `ε : 𝟙 ≅ 0` (coherent with the associator and unitors), the symmetry the
class of an identity surface with its right edges swapped blockwise.
See more: costantino-le-stated-skein, §5.3, p. 50 (the category Cob1,1).
Catalogue: qt-def-cobordism-category-of-bordered-surfaces-source-category-of-a. -/
structure BorderedCobordismCategory (C : Type w₁) [Category.{w₂} C] [MonoidalCategory C]
    [SymmetricCategory C] where
  /-- The objects. -/
  obj : ℕ ≃ C
  /-- The morphism of a surface. -/
  toHom : ∀ X : IndexedSurface 𝓝, obj X.ib.nLeft ⟶ obj X.ib.nRight
  exists_toHom : ∀ {k l : ℕ} (f : obj k ⟶ obj l), ∃ (X : IndexedSurface 𝓝) (hk : X.ib.nLeft = k)
    (hl : X.ib.nRight = l),
      toHom X = eqToHom (congrArg obj hk) ≫ f ≫ eqToHom (congrArg obj hl.symm)
  toHom_eq_iff : ∀ (X Y : IndexedSurface 𝓝) (hk : X.ib.nLeft = Y.ib.nLeft)
    (hl : X.ib.nRight = Y.ib.nRight), toHom X = eqToHom (congrArg obj hk) ≫ toHom Y ≫
      eqToHom (congrArg obj hl.symm) ↔ X.IsHomeomorphic Y
  toHom_comp : ∀ (X Y Z : IndexedSurface 𝓝) h hL hR, X.IsComposite Y Z h hL hR →
    toHom Z = eqToHom (congrArg obj hL) ≫ toHom X ≫ eqToHom (congrArg obj h) ≫ toHom Y ≫
      eqToHom (congrArg obj hR.symm)
  /-- The tensor structure on objects. -/
  μ : ∀ k l, obj k ⊗ obj l ≅ obj (k + l)
  toHom_sum : ∀ X Y : IndexedSurface 𝓝,
    toHom (X.sum Y) = (μ _ _).inv ≫ (toHom X ⊗ₘ toHom Y) ≫ (μ _ _).hom
  μ_assoc : ∀ k l m, ((μ k l).hom ▷ obj m) ≫ (μ (k + l) m).hom ≫
      eqToHom (congrArg obj (Nat.add_assoc k l m)) =
    (α_ (obj k) (obj l) (obj m)).hom ≫ (obj k ◁ (μ l m).hom) ≫ (μ k (l + m)).hom
  /-- The unit `𝟙 ≅ 0`. -/
  ε : 𝟙_ C ≅ obj 0
  μ_leftUnitor : ∀ k,
    (ε.hom ▷ obj k) ≫ (μ 0 k).hom ≫ eqToHom (congrArg obj (Nat.zero_add k)) = (λ_ (obj k)).hom
  μ_rightUnitor : ∀ k,
    (obj k ◁ ε.hom) ≫ (μ k 0).hom ≫ eqToHom (congrArg obj (Nat.add_zero k)) = (ρ_ (obj k)).hom
  braiding_eq : ∀ k l (X : IndexedSurface 𝓝) (hL : X.ib.nLeft = k + l)
    (hR : X.ib.nRight = k + l), toHom X = eqToHom (congrArg obj (hL.trans hR.symm)) →
      (β_ (obj k) (obj l)).hom = (μ k l).hom ≫ eqToHom (congrArg obj hL.symm) ≫
        toHom (X.reindexRight ((finCongr hR).trans finAddFlip)) ≫ (μ l k).inv

namespace FinBim

variable (K : Type) [Field K]

/-- An `(A, A')`-bimodule over `K`: commuting left `A`- and right `A'`-actions.
See more: costantino-le-stated-skein, Definition 3 (Uq2(sl2)-finBim).
Catalogue: qt-def-the-category-uq2-sl2-finbim. -/
structure Bimodule (A A' : Type) [Ring A] [Algebra K A] [Ring A'] [Algebra K A'] where
  /-- The underlying vector space. -/
  V : Type
  [addCommGroup : AddCommGroup V]
  [module : Module K V]
  /-- The left action. -/
  left : A →ₐ[K] Module.End K V
  /-- The right action. -/
  right : A'ᵐᵒᵖ →ₐ[K] Module.End K V
  commute : ∀ a a', Commute (left a) (right a')

attribute [instance] Bimodule.addCommGroup Bimodule.module

/-- `U^{⊗n} = ⨂_{i < n} U`.
See more: costantino-le-stated-skein, Definition 3 (Uq2(sl2)-finBim).
Catalogue: qt-def-the-category-uq2-sl2-finbim. -/
abbrev tensorPow (U : Type) [Ring U] [Algebra K U] (n : ℕ) : Type := ⨂[K] _ : Fin n, U

variable {K} {A₁ A₂ A₃ : Type} [Ring A₁] [Algebra K A₁] [Ring A₂] [Algebra K A₂] [Ring A₃]
  [Algebra K A₃]

/-- `[B] = [B']`: a `K`-isomorphism intertwining both actions.
See more: costantino-le-stated-skein, Definition 3 (Uq2(sl2)-finBim).
Catalogue: qt-def-the-category-uq2-sl2-finbim. -/
def Bimodule.IsIso (B B' : Bimodule K A₁ A₂) : Prop :=
  ∃ e : B.V ≃ₗ[K] B'.V, (∀ a v, e (B.left a v) = B'.left a (e v)) ∧
    ∀ a v, e (B.right a v) = B'.right a (e v)

open Classical in
/-- `B` is a direct sum of finite-dimensional sub-bimodules.
See more: costantino-le-stated-skein, Definition 3 (Uq2(sl2)-finBim).
Catalogue: qt-def-the-category-uq2-sl2-finbim. -/
def Bimodule.IsFinDimSum (B : Bimodule K A₁ A₂) : Prop :=
  ∃ (ι : Type) (N : ι → Submodule K B.V), DirectSum.IsInternal N ∧ ∀ i, FiniteDimensional K (N i) ∧
    (∀ a, ∀ v ∈ N i, B.left a v ∈ N i) ∧ ∀ a, ∀ v ∈ N i, B.right a v ∈ N i

/-- The balancing relations `v a ⊗ v' - v ⊗ a v'` of `B ⊗_{A₂} B'` inside `B ⊗_K B'`.
See more: costantino-le-stated-skein, Definition 3 (Uq2(sl2)-finBim).
Catalogue: qt-def-the-category-uq2-sl2-finbim. -/
def balancing (B : Bimodule K A₁ A₂) (B' : Bimodule K A₂ A₃) : Submodule K (B.V ⊗[K] B'.V) :=
  Submodule.span K {x | ∃ a v v', x = B.right (.op a) v ⊗ₜ v' - v ⊗ₜ B'.left a v'}

/-- `[B''] = [B ⊗_{A₂} B']`: `(B ⊗_K B') / balancing ≅ B''` intertwining the outer actions.
See more: costantino-le-stated-skein, Definition 3 (Uq2(sl2)-finBim).
Catalogue: qt-def-the-category-uq2-sl2-finbim. -/
def Bimodule.IsTensor (B : Bimodule K A₁ A₂) (B' : Bimodule K A₂ A₃) (B'' : Bimodule K A₁ A₃) :
    Prop :=
  ∃ e : (B.V ⊗[K] B'.V ⧸ balancing B B') ≃ₗ[K] B''.V,
    (∀ a v v', e (Submodule.Quotient.mk (B.left a v ⊗ₜ v')) =
      B''.left a (e (Submodule.Quotient.mk (v ⊗ₜ v')))) ∧
    ∀ a v v', e (Submodule.Quotient.mk (v ⊗ₜ B'.right a v')) =
      B''.right a (e (Submodule.Quotient.mk (v ⊗ₜ v')))

variable {U : Type} [Ring U] [Algebra K U] {n m n' m' : ℕ}

variable {R O : Type} [CommRing R] [Algebra R K] [AddCommGroup O] [Module R O] in
/-- `B` is integrable for `pair : U → (O → K)` (a working reading of CL's direct-sum
condition; §1.5, Theorem 4, proof of Theorem 5.3): a direct sum of finite-dimensional
sub-bimodules, each pair-rational, i.e. every matrix coefficient
`u ↦ φ (u₁ ⊗ ⋯ ⊗ u_n · v)` of either action is a `K`-combination of `u ↦ ⟨u₁ ⊗ ⋯ ⊗ u_n, x⟩`,
`x ∈ O^{⊗n}` (equivalently, the action is induced through `pair` by a coaction into
`O^{⊗n} ⊗ B`). For `U_{q²}(sl₂)` and `O_{q²}(SL₂)` these are the type-1 modules `⊕ V_j`.
See more: costantino-le-stated-skein, Definition 3 (Uq2(sl2)-finBim).
Catalogue: qt-def-the-category-uq2-sl2-finbim. -/
def Bimodule.IsIntegrable (pair : U → O →ₗ[R] K)
    (B : Bimodule K (tensorPow K U n) (tensorPow K U m)) : Prop :=
  B.IsFinDimSum ∧
    (∀ v (φ : Module.Dual K B.V), (fun u => φ (B.left (PiTensorProduct.tprod K u) v)) ∈
      Submodule.span K (range fun (x : ⨂[R]^n O) (u : Fin n → U) =>
        PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra R (Fin n) K).compLinearMap
          (pair ∘ u)) x)) ∧
    ∀ v (φ : Module.Dual K B.V), (fun u => φ (B.right (.op (PiTensorProduct.tprod K u)) v)) ∈
      Submodule.span K (range fun (x : ⨂[R]^m O) (u : Fin m → U) =>
        PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra R (Fin m) K).compLinearMap
          (pair ∘ u)) x)

/-- `[B''] = [B ⊗_K B']` over `U^{⊗(n+n')}`, `U^{⊗(m+m')}`: a `K`-isomorphism `B ⊗_K B' ≅ B''`
under which `(u ⊗ u') (v ⊗ v') (w ⊗ w') = (u v w) ⊗ (u' v' w')` on pure tensors of `U`
(`Fin.append`: the factors of `B` first).
See more: costantino-le-stated-skein, Definition 3 (Uq2(sl2)-finBim).
Catalogue: qt-def-the-category-uq2-sl2-finbim. -/
def Bimodule.IsExternalTensor (B : Bimodule K (tensorPow K U n) (tensorPow K U m))
    (B' : Bimodule K (tensorPow K U n') (tensorPow K U m'))
    (B'' : Bimodule K (tensorPow K U (n + n')) (tensorPow K U (m + m'))) : Prop :=
  ∃ e : B.V ⊗[K] B'.V ≃ₗ[K] B''.V,
    (∀ (u : Fin n → U) (u' : Fin n' → U) v v',
      e (B.left (PiTensorProduct.tprod K u) v ⊗ₜ B'.left (PiTensorProduct.tprod K u') v') =
        B''.left (PiTensorProduct.tprod K (Fin.append u u')) (e (v ⊗ₜ v'))) ∧
    ∀ (u : Fin m → U) (u' : Fin m' → U) v v',
      e (B.right (.op (PiTensorProduct.tprod K u)) v ⊗ₜ
          B'.right (.op (PiTensorProduct.tprod K u')) v') =
        B''.right (.op (PiTensorProduct.tprod K (Fin.append u u'))) (e (v ⊗ₜ v'))

/-- `B'` is `B` with the factors of its right action renumbered by `τ`: `u₁ ⊗ ⋯ ⊗ u_{m'}` acts on
`B'` as `u_{τ 1} ⊗ ⋯ ⊗ u_{τ m}` on `B`.
See more: costantino-le-stated-skein, Definition 3 (Uq2(sl2)-finBim).
Catalogue: qt-def-the-category-uq2-sl2-finbim. -/
def Bimodule.IsReindexRight (τ : Fin m ≃ Fin m')
    (B : Bimodule K (tensorPow K U n) (tensorPow K U m))
    (B' : Bimodule K (tensorPow K U n) (tensorPow K U m')) : Prop :=
  ∃ e : B.V ≃ₗ[K] B'.V, (∀ a v, e (B.left a v) = B'.left a (e v)) ∧
    ∀ (u : Fin m' → U) v, e (B.right (.op (PiTensorProduct.tprod K (u ∘ τ))) v) =
      B'.right (.op (PiTensorProduct.tprod K u)) (e v)

end FinBim

open FinBim in
/-- `U-finBim` realised on the symmetric monoidal `D`: objects `(n, [M])`, `M` a right
`U^{⊗n}`-module (a `(U^{⊗0}, U^{⊗n})`-bimodule) integrable for `pair` (a direct sum of
finite-dimensional pair-rational ones, CL's type-1 reading); morphisms the classes `[B]` of
integrable bimodules; composition `[B ⊗ B']`; `(n, [M]) ⊗ (m, [M']) = (n + m, [M ⊗_K M'])`,
`[B] ⊗ [B'] = [B ⊗_K B']`; the symmetry the class of an identity with its right factors swapped
blockwise. Unlike CL Definition 3, `[B]` is not required to satisfy `[M ⊗ B] = [M']`: with that
condition the stated skein TQFT has no realisation.
See more: costantino-le-stated-skein, Definition 3 (Uq2(sl2)-finBim).
Catalogue: qt-def-the-category-uq2-sl2-finbim. -/
structure FinBimCategory (K U : Type) [Field K] [Ring U] [Algebra K U] {R O : Type} [CommRing R]
    [Algebra R K] [AddCommGroup O] [Module R O] (pair : U → O →ₗ[R] K) (D : Type w₃)
    [Category.{w₄} D] [MonoidalCategory D] [SymmetricCategory D] where
  /-- The object `(n, [M])`. -/
  obj : ∀ n (M : Bimodule K (tensorPow K U 0) (tensorPow K U n)), M.IsIntegrable pair → D
  obj_eq_iff : ∀ n M M' hM hM', obj n M hM = obj n M' hM' ↔ M.IsIso M'
  obj_injective : ∀ n m M M' hM hM', obj n M hM = obj m M' hM' → n = m
  exists_obj : ∀ X, ∃ n M hM, obj n M hM = X
  /-- The morphism `[B]`. -/
  toHom : ∀ {n m M M'} (hM hM') (B : Bimodule K (tensorPow K U n) (tensorPow K U m)),
    B.IsIntegrable pair → (obj n M hM ⟶ obj m M' hM')
  toHom_eq_iff : ∀ {n m M M' hM hM'} (B B' hB hB'),
    toHom (n := n) (m := m) (M := M) (M' := M') hM hM' B hB = toHom hM hM' B' hB' ↔ B.IsIso B'
  exists_toHom : ∀ {n m M M' hM hM'} (f : obj n M hM ⟶ obj m M' hM'),
    ∃ B hB, toHom hM hM' B hB = f
  toHom_comp : ∀ {n m l M M' M'' hM hM' hM''} (B B' B'' hB hB' hB''), B.IsTensor B' B'' →
    toHom (n := n) (m := l) (M := M) (M' := M'') hM hM'' B'' hB'' =
      toHom (m := m) (M' := M') hM hM' B hB ≫ toHom hM' hM'' B' hB'
  /-- `(n + m, [M ⊗_K M']) ≅ (n, [M]) ⊗ (m, [M'])`. -/
  tensorObjIso : ∀ {n m} {M : Bimodule K (tensorPow K U 0) (tensorPow K U n)}
    {M' : Bimodule K (tensorPow K U 0) (tensorPow K U m)}
    {M'' : Bimodule K (tensorPow K U 0) (tensorPow K U (n + m))} (hM hM' hM''),
    M.IsExternalTensor M' M'' → (obj (n + m) M'' hM'' ≅ obj n M hM ⊗ obj m M' hM')
  toHom_tensor : ∀ {n m n' m'} {M : Bimodule K (tensorPow K U 0) (tensorPow K U n)}
    {N : Bimodule K (tensorPow K U 0) (tensorPow K U m)}
    {M' : Bimodule K (tensorPow K U 0) (tensorPow K U n')}
    {N' : Bimodule K (tensorPow K U 0) (tensorPow K U m')}
    {M'' : Bimodule K (tensorPow K U 0) (tensorPow K U (n + n'))}
    {N'' : Bimodule K (tensorPow K U 0) (tensorPow K U (m + m'))} (hM hN hM' hN' hM'' hN'')
    (hMt : M.IsExternalTensor M' M'') (hNt : N.IsExternalTensor N' N'')
    (B : Bimodule K (tensorPow K U n) (tensorPow K U m))
    (B' : Bimodule K (tensorPow K U n') (tensorPow K U m'))
    (B'' : Bimodule K (tensorPow K U (n + n')) (tensorPow K U (m + m'))) (hB hB' hB''),
    B.IsExternalTensor B' B'' → toHom hM'' hN'' B'' hB'' =
      (tensorObjIso hM hM' hM'' hMt).hom ≫ (toHom hM hN B hB ⊗ₘ toHom hM' hN' B' hB') ≫
        (tensorObjIso hN hN' hN'' hNt).inv
  braiding_eq : ∀ {n m} {M : Bimodule K (tensorPow K U 0) (tensorPow K U n)}
    {M' : Bimodule K (tensorPow K U 0) (tensorPow K U m)}
    {M'' : Bimodule K (tensorPow K U 0) (tensorPow K U (n + m))}
    {M''' : Bimodule K (tensorPow K U 0) (tensorPow K U (m + n))} (hM hM' hM'' hM''')
    (h : M.IsExternalTensor M' M'') (h' : M'.IsExternalTensor M M''')
    (J : Bimodule K (tensorPow K U (n + m)) (tensorPow K U (n + m))) (hJ)
    (P : Bimodule K (tensorPow K U (n + m)) (tensorPow K U (m + n))) (hP),
    toHom hM'' hM'' J hJ = 𝟙 _ → J.IsReindexRight finAddFlip P →
      (β_ (obj n M hM) (obj m M' hM')).hom =
        (tensorObjIso hM hM' hM'' h).inv ≫ toHom hM'' hM''' P hP ≫
          (tensorObjIso hM' hM hM''' h').hom

namespace ArcMarkedSurface

variable {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- Heights increase with `y` along each vertical side of the square `I × I ≅ B` (Figure 24).
See more: costantino-le-stated-skein, §5.2, p. 49 (the bijection gamma to gamma-bar).
Catalogue: qt-con-from-a-boundary-m-tangle-to-its-associated-boundary-s-tangle. -/
def IsUpwardOrdered (h : F ≃ₜ I × I) (P : Set (F × Icc (-1 : ℝ) 1)) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, (h x.1).1 = (h y.1).1 → (h x.1).2 < (h y.1).2 → (x.2 : ℝ) < y.2

/-- `β = γ̄` in the positive bigon `B ≅ I × I` (edges along the boundary orientation of `o`, so an
orientation-preserving `h` sends `e_l` down `{0} × I` and `e_r` up `{1} × I`): `γ` is
`∂M`-isotopic to an upward-ordered `γ'` whose diagram, heights squashed fibrewise monotonically,
is `β`.
See more: costantino-le-stated-skein, §5.2, p. 49 (the bijection gamma to gamma-bar).
Catalogue: qt-con-from-a-boundary-m-tangle-to-its-associated-boundary-s-tangle. -/
def Tangle.IsBar {B : ArcMarkedSurface 𝓝 F} {eL eR : B.Edge}
    (_hB : (B.IsPuncturedPolygon 2 0 ∧ eL ≠ eR)) [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
    [SecondCountableTopology F] (o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1))
    (_hS : B.IsPositive o) (h : F ≃ₜ I × I) (γ : B.Tangle) (β : StatedSkein.SquareTangle) :
    Prop :=
  (∀ t, h (B.edge eL t) = (0, σ t) ∧ h (B.edge eR t) = (1, t)) ∧ ∃ γ' : B.Tangle,
    γ.Isotopic γ' ∧ IsUpwardOrdered h γ'.ends ∧ ∃ ψ : C(F × Icc (-1 : ℝ) 1, ℝ),
      (∀ x, StrictMono fun z => ψ (x, z)) ∧
        range β.toFun = (fun p => (((h p.1).1 : ℝ), ((h p.1).2 : ℝ), ψ p)) '' γ'.ribbon

end ArcMarkedSurface

namespace StatedSkein

/-- `q^{1/2} = T`, a unit of `R = ℤ[q^{±1/2}]`.
See more: costantino-le-stated-skein, §5.3, p. 50.
Catalogue: qt-con-the-stated-skein-tqft-functor-s-cob1-1-uq2-sl2-finbim. -/
def sqrtQ : ℤ[T;T⁻¹]ˣ := (isUnit_T 1).unit

variable {K U : Type} [Field K] [Algebra ℤ[T;T⁻¹] K] [Ring U] [Algebra K U]

/-- `⟨u₁ ⊗ ⋯ ⊗ u_n, ·⟩ = ∏ᵢ ⟨uᵢ, ·⟩ : O^{⊗n} → K`.
See more: costantino-le-stated-skein, §5.3, p. 50.
Catalogue: qt-con-the-stated-skein-tqft-functor-s-cob1-1-uq2-sl2-finbim. -/
def pairEval (pair : U → QuantumSLTwo ℤ[T;T⁻¹] (sqrtQ ^ 4) →ₗ[ℤ[T;T⁻¹]] K) {n : ℕ}
    (u : Fin n → U) : (⨂[ℤ[T;T⁻¹]]^n (QuantumSLTwo ℤ[T;T⁻¹] (sqrtQ ^ 4))) →ₗ[ℤ[T;T⁻¹]] K :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℤ[T;T⁻¹] (Fin n) K).compLinearMap (pair ∘ u))

open FinBim Kauffman in
/-- `S : Cob₁,₁ → U-finBim`: `X ↦ [K ⊗_R S(X)]`, `U^{⊗n}` acting through `pair` on `Δ_L` (left
edges), `U^{⊗m}` on `Δ_R` (right); `n ↦ (n, [K ⊗_R S(B)^{⊗n}])`, that of an identity surface.
CL's condition `[M ⊗ S(X)] = [M']` is not imposed (it fails for an edgeless annulus).
See more: costantino-le-stated-skein, §5.3, p. 50.
Catalogue: qt-con-the-stated-skein-tqft-functor-s-cob1-1-uq2-sl2-finbim. -/
structure SkeinTQFT [IsFractionRing ℤ[T;T⁻¹] K]
    (pair : U → QuantumSLTwo ℤ[T;T⁻¹] (sqrtQ ^ 4) →ₗ[ℤ[T;T⁻¹]] K) {C : Type w₁} [Category.{w₂} C]
    [MonoidalCategory C] [SymmetricCategory C] {D : Type w₃} [Category.{w₄} D]
    [MonoidalCategory D] [SymmetricCategory D] (Cob : BorderedCobordismCategory 𝓝 C)
    (Bim : FinBimCategory K U pair D) (B : IndexedSurface 𝓝) (bL bR : B.S.Edge) where
  /-- The functor. -/
  toFunctor : C ⥤ D
  /-- `Δ_L`, `Δ_R` of each surface. -/
  coaction : ∀ X : IndexedSurface 𝓝, EdgeBicomodule X.S X.o ℤ[T;T⁻¹] sqrtQ B.S B.o X.ib bL bR
  /-- The bimodule `K ⊗_R S(X)`. -/
  bimod : ∀ X : IndexedSurface 𝓝,
    Bimodule K (tensorPow K U X.ib.nLeft) (tensorPow K U X.ib.nRight)
  /-- Its identification with `K ⊗_R S(X)`. -/
  equiv : ∀ X, K ⊗[ℤ[T;T⁻¹]] StatedSkeinAlgebra X.S X.o ℤ[T;T⁻¹] sqrtQ ≃ₗ[K] (bimod X).V
  left_tprod : ∀ X u x, (bimod X).left (PiTensorProduct.tprod K u) (equiv X (1 ⊗ₜ x)) =
    equiv X (map (pairEval pair u) LinearMap.id ((coaction X).coactLeft x))
  right_tprod : ∀ X u x, (bimod X).right (.op (PiTensorProduct.tprod K u)) (equiv X (1 ⊗ₜ x)) =
    equiv X (TensorProduct.comm _ _ _
      (map LinearMap.id (pairEval pair u) ((coaction X).coactRight x)))
  bimod_isIntegrable : ∀ X, (bimod X).IsIntegrable pair
  /-- The module of the object `n`. -/
  objModule : ∀ n, Bimodule K (tensorPow K U 0) (tensorPow K U n)
  objModule_isIntegrable : ∀ n, (objModule n).IsIntegrable pair
  objModule_iso : ∀ X, (∃ h, Cob.toHom X = eqToHom (congrArg Cob.obj h)) →
    ∃ e : (objModule X.ib.nRight).V ≃ₗ[K] (bimod X).V,
      ∀ a v, e ((objModule _).right a v) = (bimod X).right a (e v)
  obj_eq : ∀ n, toFunctor.obj (Cob.obj n) = Bim.obj n (objModule n) (objModule_isIntegrable n)
  map_toHom : ∀ X, toFunctor.map (Cob.toHom X) = eqToHom (obj_eq _) ≫
    Bim.toHom _ _ (bimod X) (bimod_isIntegrable X) ≫ eqToHom (obj_eq _).symm

end StatedSkein
