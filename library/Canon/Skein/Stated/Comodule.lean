import Canon.Skein.Stated.Bigon
import Mathlib.LinearAlgebra.TensorPower.Basic

noncomputable section

open Set unitInterval TensorProduct
open scoped Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {F₀ : Type*} [TopologicalSpace F₀] [ChartedSpace H F₀]

/-- The map `f` of a surface `F` to itself moves points only near the arc `e`: it is the identity
outside an embedded square that has `e` in its interior. Of a map of a disc this asks nothing. -/
def ComplementaryLemmas.IsSupportedNear {F : Type*} [TopologicalSpace F] (e : C(I, F)) (f : C(F, F)) :
    Prop :=
  ∃ D : C(I × I, F), Function.Injective D ∧ range e ⊆ interior (range D) ∧ ∀ x ∉ range D, f x = x

namespace ArcMarkedSurface

variable {S : ArcMarkedSurface 𝓝 F}

open Classical in
/-- The ends `(arc, end)` of `L` over the edge `e`: the points of `L ∩ e`.
See more: costantino-le-stated-skein, §4.3, unnumbered (paragraph before Lemma 4.5).
Catalogue: qt-def-be-d-s-o-and-be-s-o. -/
def StatedTangle.edgeEnds (L : S.StatedTangle) (e : S.Edge) : Finset (L.κ × Bool) :=
  let mid : I := ⟨1 / 2, by norm_num, by norm_num⟩
  Finset.univ.filter fun u => (L.arc u.1 (mid, cond u.2 1 0, mid)).1 ∈ range (S.edge e)

open Classical in
/-- The rank `i - 1` of `u = xᵢ` among the points of `L ∩ e` in decreasing height: the number of
ends over `e` strictly higher than `u`.
See more: costantino-le-stated-skein, §4.3, unnumbered (paragraph before Lemma 4.5).
Catalogue: qt-not-relabeled-states-and-j. -/
def StatedTangle.edgeRank (L : S.StatedTangle) (e : S.Edge) (u : L.κ × Bool) : ℕ :=
  let mid : I := ⟨1 / 2, by norm_num, by norm_num⟩
  ((L.edgeEnds e).filter fun u' => ((L.arc u.1 (mid, cond u.2 1 0, mid)).2 : ℝ) <
    (L.arc u'.1 (mid, cond u'.2 1 0, mid)).2).card

variable (S) in
/-- `B_{e,d}`: the stated tangles `α` with `|α ∩ e| = d`, every point of `α ∩ e` stated `+`
(`B_{e,d}(S; o)` is its intersection with `B(S; o)`).
See more: costantino-le-stated-skein, §4.3, unnumbered (paragraph before Lemma 4.5).
Catalogue: qt-def-be-d-s-o-and-be-s-o. -/
def edgePlusPart (e : S.Edge) (d : ℕ) : Set S.StatedTangle :=
  {L | (L.edgeEnds e).card = d ∧ ∀ u ∈ L.edgeEnds e, L.state u.1 u.2 = 1}

variable (S) in
/-- `B_e = ⋃_{d ≥ 0} B_{e,d}`: every point of `α ∩ e` stated `+`.
See more: costantino-le-stated-skein, §4.3, unnumbered (paragraph before Lemma 4.5).
Catalogue: qt-def-be-d-s-o-and-be-s-o. -/
def edgePlus (e : S.Edge) : Set S.StatedTangle := ⋃ d, S.edgePlusPart e d

variable (S) in
/-- `B_{m,n} = (⋂ᵢ B_{e^L_i, mᵢ}) ∩ (⋂ⱼ B_{e^R_j, nⱼ})`.
See more: costantino-le-stated-skein, §4.3, unnumbered (paragraph before Theorem 4.6).
Catalogue: qt-def-bm-n-s-o. -/
def indexedPlusPart (ib : S.IndexedBoundary) (m : Fin ib.nLeft → ℕ) (n : Fin ib.nRight → ℕ) :
    Set S.StatedTangle :=
  (⋂ i, S.edgePlusPart (ib.edges (.inl i)) (m i)) ∩ ⋂ j, S.edgePlusPart (ib.edges (.inr j)) (n j)

open Classical in
/-- `α(η)`: `α` with the state of `xᵢ ∈ α ∩ e` (decreasing height) replaced by `ηᵢ`, `i < d`.
See more: costantino-le-stated-skein, §4.3, unnumbered (paragraph before Lemma 4.5).
Catalogue: qt-not-relabeled-states-and-j. -/
def StatedTangle.relabel (L : S.StatedTangle) (e : S.Edge) {d : ℕ} (η : Fin d → ℤˣ) :
    S.StatedTangle :=
  { L with state := fun a b => if h : (a, b) ∈ L.edgeEnds e ∧ L.edgeRank e (a, b) < d
      then η ⟨_, h.2⟩ else L.state a b }

/-- `α_j = α(+, …, +, -, …, -)`, `d = |α ∩ e|`: the `j` lowest points of `α ∩ e` stated `-`.
See more: costantino-le-stated-skein, §4.3, unnumbered (paragraph before Lemma 4.5).
Catalogue: qt-not-relabeled-states-and-j. -/
def StatedTangle.relabelTrailing (L : S.StatedTangle) (e : S.Edge) (j : ℕ) : S.StatedTangle :=
  L.relabel e fun i : Fin (L.edgeEnds e).card => if (L.edgeEnds e).card ≤ i + j then -1 else 1

open Classical in
/-- `α_{j,h}`: the `jᵢ` lowest points on `e^L_i` and the `hₖ` lowest on `e^R_k` stated `-` (so
the state stays increasing), every other state unchanged.
See more: costantino-le-stated-skein, §4.3, unnumbered (paragraph before Theorem 4.6).
Catalogue: qt-not-j-h. -/
def StatedTangle.relabelIndexed (L : S.StatedTangle) (ib : S.IndexedBoundary)
    (j : Fin ib.nLeft → ℕ) (h : Fin ib.nRight → ℕ) : S.StatedTangle :=
  { L with state := fun a b => if ∃ x, (a, b) ∈ L.edgeEnds (ib.edges x) ∧
      (L.edgeEnds (ib.edges x)).card ≤ L.edgeRank (ib.edges x) (a, b) + Sum.elim j h x
      then -1 else L.state a b }

end ArcMarkedSurface

namespace LinearMap

variable {R M C : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid C]
  [Module R C]

/-- `(Δ₁ ⊗ id^{m-1}) ∘ ⋯ ∘ (Δ_{m-1} ⊗ id) ∘ Δ_m : M → M ⊗ C^{⊗m}` (factor `j` from `Δ_j`),
`x ↦ x ⊗ 1` for `m = 0`.
See more: costantino-le-stated-skein, p. 29, unnumbered.
Catalogue: qt-con-bicomodule-algebra-structure-on-s-s-for-a-surface-with-index. -/
def iterCoactRight : (m : ℕ) → (Fin m → M →ₗ[R] M ⊗[R] C) → M →ₗ[R] M ⊗[R] ⨂[R]^m C
  | 0, _ => lTensor M (PiTensorProduct.isEmptyEquiv (R := R) (s := fun _ : Fin 0 => C)
      (Fin 0)).symm.toLinearMap ∘ₗ (TensorProduct.rid R M).symm.toLinearMap
  | m + 1, c => lTensor M ((TensorPower.mulEquiv (R := R) (M := C) (n := m) (m := 1)).toLinearMap ∘ₗ
      lTensor _ (PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ : Fin 1 => C)
        0).symm.toLinearMap) ∘ₗ (TensorProduct.assoc R M _ C).toLinearMap ∘ₗ
      (iterCoactRight m (Fin.init c)).rTensor C ∘ₗ c (Fin.last m)

/-- `(id^{n-1} ⊗ Δ_n) ∘ ⋯ ∘ (id ⊗ Δ₂) ∘ Δ₁ : M → C^{⊗n} ⊗ M` (factor `i` from `Δ_i`),
`x ↦ 1 ⊗ x` for `n = 0`.
See more: costantino-le-stated-skein, p. 29, unnumbered.
Catalogue: qt-con-bicomodule-algebra-structure-on-s-s-for-a-surface-with-index. -/
def iterCoactLeft : (n : ℕ) → (Fin n → M →ₗ[R] C ⊗[R] M) → M →ₗ[R] (⨂[R]^n C) ⊗[R] M
  | 0, _ => rTensor M (PiTensorProduct.isEmptyEquiv (R := R) (s := fun _ : Fin 0 => C)
      (Fin 0)).symm.toLinearMap ∘ₗ (TensorProduct.lid R M).symm.toLinearMap
  | n + 1, c => rTensor M ((TensorPower.mulEquiv (R := R) (M := C) (n := n) (m := 1)).toLinearMap ∘ₗ
      lTensor _ (PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ : Fin 1 => C)
        0).symm.toLinearMap) ∘ₗ (TensorProduct.assoc R _ C M).symm.toLinearMap ∘ₗ
      (c (Fin.last n)).lTensor _ ∘ₗ iterCoactLeft n (Fin.init c)

end LinearMap

namespace Kauffman

open ArcMarkedSurface

variable (S : ArcMarkedSurface 𝓝 F) [FiniteDimensional ℝ E]
  [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
  (o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)) (R : Type*)
  [CommRing R] (ω : Rˣ) (B : ArcMarkedSurface 𝓝 F₀)
  [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F₀] [SecondCountableTopology F₀]
  (oB : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F₀ × Icc (-1 : ℝ) 1))

/-- The data of `Δ_e`: the gluing `S = S ∪_{e = e_l} B` with a bigon `B` (`e(t) ~ e_l(1 - t)`) and
the split of `S(S ⊔ B)`. The projection `π` carries `e_r` onto `e` and every other edge of `S` onto
itself, and `π|_S` is the identity outside a square round `e`. So `π|_S` is the canonical
identification of `S` with what is left of `S` when a bigon with the right edge `e` is cut out.
See more: costantino-le-stated-skein, §3.2, unnumbered, equations (36)-(37).
See more: korinman-stated-skein-survey, §2.3, prose.
Catalogue: qt-def-the-coaction-e. -/
structure RightEdgeCoaction (e : S.Edge) (bL bR : B.Edge) (π : C(F ⊕ F₀, F)) extends
    SplitGluing R ω S o S B o oB e bL π where
  isBigon : (B.IsPuncturedPolygon 2 0 ∧ bL ≠ bR)
  edge_eq : (∀ t, π (.inr (B.edge bR t)) = S.edge e t) ∧
    ∀ c ≠ e, ∀ t, π (.inl (S.edge c t)) = S.edge c t
  isSupportedNear : ComplementaryLemmas.IsSupportedNear (S.edge e) (π.comp ⟨Sum.inl, continuous_inl⟩)

variable {S o R ω B oB} in
/-- `Δ_e : S(S) → S(S) ⊗ S(B)`, `Δ_e(x) = Σ_η x_η ⊗ α_η^μ`: splitting, then
`[L₁ ⊔ L₂] ↦ [L₁] ⊗ [L₂]`.
See more: costantino-le-stated-skein, §3.2, unnumbered, equations (36)-(37).
See more: korinman-stated-skein-survey, §2.3, prose.
Catalogue: qt-def-the-coaction-e. -/
def RightEdgeCoaction.toLinearMap {e : S.Edge} {bL bR : B.Edge} {π : C(F ⊕ F₀, F)}
    (Δ : RightEdgeCoaction S o R ω B oB e bL bR π) :
    StatedSkeinAlgebra S o R ω →ₗ[R] StatedSkeinAlgebra S o R ω ⊗[R] StatedSkeinAlgebra B oB R ω :=
  Δ.split.toLinearMap ∘ₗ Δ.gluing.toLinearMap

/-- The data of `_eΔ : S(S) → S(B) ⊗ S(S)`: the gluing `S = B ∪_{e_r = e} S` and the split of
`S(B ⊔ S)`. The projection `π` carries `e_l` onto `e` and every other edge of `S` onto itself, and
`π|_S` is the identity outside a square round `e`.
See more: costantino-le-stated-skein, p. 29, unnumbered.
Catalogue: qt-con-bicomodule-algebra-structure-on-s-s-for-a-surface-with-index. -/
structure LeftEdgeCoaction (e : S.Edge) (bL bR : B.Edge) (π : C(F₀ ⊕ F, F)) extends
    SplitGluing R ω S o B S oB o bR e π where
  isBigon : (B.IsPuncturedPolygon 2 0 ∧ bL ≠ bR)
  edge_eq : (∀ t, π (.inl (B.edge bL t)) = S.edge e t) ∧
    ∀ c ≠ e, ∀ t, π (.inr (S.edge c t)) = S.edge c t
  isSupportedNear : ComplementaryLemmas.IsSupportedNear (S.edge e) (π.comp ⟨Sum.inr, continuous_inr⟩)

variable {S o R ω B oB} in
/-- `_eΔ : S(S) → S(B) ⊗ S(S)`.
See more: costantino-le-stated-skein, p. 29, unnumbered.
Catalogue: qt-con-bicomodule-algebra-structure-on-s-s-for-a-surface-with-index. -/
def LeftEdgeCoaction.toLinearMap {e : S.Edge} {bL bR : B.Edge} {π : C(F₀ ⊕ F, F)}
    (Δ : LeftEdgeCoaction S o R ω B oB e bL bR π) :
    StatedSkeinAlgebra S o R ω →ₗ[R] StatedSkeinAlgebra B oB R ω ⊗[R] StatedSkeinAlgebra S o R ω :=
  Δ.split.toLinearMap ∘ₗ Δ.gluing.toLinearMap

/-- The data of `Δ_L`, `Δ_R` for an indexed boundary: `S(B) ≅ O_{q²}(SL₂)` (`q² = ω⁴`, arcs to
generators) and the coaction of every left and every right edge.
See more: costantino-le-stated-skein, p. 29, unnumbered.
Catalogue: qt-con-bicomodule-algebra-structure-on-s-s-for-a-surface-with-index. -/
structure EdgeBicomodule (ib : S.IndexedBoundary) (bL bR : B.Edge) where
  /-- `S(B) ≅ O_{q²}(SL₂)`. -/
  bigonEquiv : StatedSkeinAlgebra B oB R ω ≃ₐ[R] QuantumSLTwo R (ω ^ 4)
  bigonEquiv_arc : ∀ α : B.Tangle, α.IsSimpleArc bL bR → ∀ i j, bigonEquiv
    (StatedSkeinAlgebra.arcClass B oB R ω α (![1, -1] i) (![1, -1] j)) = QuantumSLTwo.gen i j
  /-- The gluings of the left edges. -/
  leftGluing : Fin ib.nLeft → C(F₀ ⊕ F, F)
  left : ∀ i, LeftEdgeCoaction S o R ω B oB (ib.edges (.inl i)) bL bR (leftGluing i)
  /-- The gluings of the right edges. -/
  rightGluing : Fin ib.nRight → C(F ⊕ F₀, F)
  right : ∀ j, RightEdgeCoaction S o R ω B oB (ib.edges (.inr j)) bL bR (rightGluing j)

variable {S o R ω B oB} {ib : S.IndexedBoundary} {bL bR : B.Edge}

/-- `Δ_L : S(S) → O_{q²}(SL₂)^{⊗n} ⊗ S(S)`.
See more: costantino-le-stated-skein, p. 29, unnumbered.
Catalogue: qt-con-bicomodule-algebra-structure-on-s-s-for-a-surface-with-index. -/
def EdgeBicomodule.coactLeft (D : EdgeBicomodule S o R ω B oB ib bL bR) :
    StatedSkeinAlgebra S o R ω →ₗ[R] (⨂[R]^ib.nLeft (QuantumSLTwo R (ω ^ 4))) ⊗[R]
      StatedSkeinAlgebra S o R ω :=
  LinearMap.iterCoactLeft _ fun i => D.bigonEquiv.toLinearMap.rTensor _ ∘ₗ (D.left i).toLinearMap

/-- `Δ_R : S(S) → S(S) ⊗ O_{q²}(SL₂)^{⊗m}`.
See more: costantino-le-stated-skein, p. 29, unnumbered.
Catalogue: qt-con-bicomodule-algebra-structure-on-s-s-for-a-surface-with-index. -/
def EdgeBicomodule.coactRight (D : EdgeBicomodule S o R ω B oB ib bL bR) :
    StatedSkeinAlgebra S o R ω →ₗ[R] StatedSkeinAlgebra S o R ω ⊗[R]
      ⨂[R]^ib.nRight (QuantumSLTwo R (ω ^ 4)) :=
  LinearMap.iterCoactRight _ fun j => D.bigonEquiv.toLinearMap.lTensor _ ∘ₗ (D.right j).toLinearMap

end Kauffman
