import Canon.RingTheory.GradedAlgebra.CrossedGroupAlgebra
import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

noncomputable section

open TensorProduct

variable {π K L : Type*} [Group π] [CommRing K] [Ring L] [Algebra K L] {𝒜 : π → Submodule K L}

namespace IsGroupGradedAlgebra

/-- The identification `⊕α Lα ≃ L` of the external direct sum of the pieces with `L`.
See more: turaev-hqft-dimension-2-group-algebras, §9.1, unnumbered.
Catalogue: qt-def-non-degenerate-algebra. -/
def decomposition (h : IsGroupGradedAlgebra 𝒜) : (DirectSum π fun α => 𝒜 α) ≃ₗ[K] L :=
  haveI := Classical.decEq π
  LinearEquiv.ofBijective (DirectSum.coeLinearMap 𝒜)
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top h.independent h.iSup_eq_top)

/-- The projection `L → Lα` along the other pieces.
See more: turaev-hqft-dimension-2-group-algebras, §9.1, unnumbered.
Catalogue: qt-def-non-degenerate-algebra. -/
def decompose (h : IsGroupGradedAlgebra 𝒜) (α : π) : L →ₗ[K] 𝒜 α :=
  DirectSum.component K π (fun α => 𝒜 α) α ∘ₗ h.decomposition.symm.toLinearMap

/-- The trace `Tr (f | L)` of an endomorphism of a π-algebra over a finite group: `L ≅ ⊕α Lα` is
projective of finite type, and this is `LinearMap.projectiveTrace K L`.
See more: turaev-hqft-dimension-2-group-algebras, §9.1, unnumbered.
Catalogue: qt-def-non-degenerate-algebra. -/
def regularTrace (h : IsGroupGradedAlgebra 𝒜) [Finite π] : Module.End K L →ₗ[K] K :=
  haveI := h.projective; haveI := h.finite
  haveI : Module.Projective K L := Module.Projective.of_equiv h.decomposition
  haveI : Module.Finite K L := Module.Finite.equiv h.decomposition
  LinearMap.projectiveTrace K L

/-- The form `η (a, b) = Tr (μ_{ab} | L)` of a π-algebra over a finite group.
See more: turaev-hqft-dimension-2-group-algebras, §9.1, unnumbered.
Catalogue: qt-def-non-degenerate-algebra. -/
def regularTraceForm (h : IsGroupGradedAlgebra 𝒜) [Finite π] : LinearMap.BilinForm K L :=
  (LinearMap.mul K L).compr₂ (h.regularTrace ∘ₗ (Algebra.lmul K L).toLinearMap)

end IsGroupGradedAlgebra

/-- A non-degenerate π-algebra (Turaev), π finite: a π-algebra `(L, 𝒜)` whose form
`η (a, b) = Tr (μ_{ab} | L)` is non-degenerate (both adjoints `L → L*` are isomorphisms).
See more: turaev-hqft-dimension-2-group-algebras, §9.1, unnumbered.
Catalogue: qt-def-non-degenerate-algebra. -/
structure IsNonDegenerateAlgebra [Finite π] (𝒜 : π → Submodule K L) : Prop where
  /-- The underlying π-algebra. -/
  toIsGroupGradedAlgebra : IsGroupGradedAlgebra 𝒜
  /-- The form `η (a, b) = Tr (μ_{ab} | L)` is non-degenerate. -/
  isPerfPair : toIsGroupGradedAlgebra.regularTraceForm.IsPerfPair

namespace IsNonDegenerateAlgebra

variable [Finite π]

/-- The copairing `Σᵢ pᵢ ⊗ qᵢ ∈ L ⊗ L` of `η`, characterised by `x = Σᵢ η (x, qᵢ) pᵢ`.
See more: turaev-hqft-dimension-2-group-algebras, §9.1, unnumbered.
Catalogue: qt-def-center-of-a-crossed-group-graded-algebra-turaev-s-center. -/
def copairing (h : IsNonDegenerateAlgebra 𝒜) : L ⊗[K] L :=
  haveI := h.toIsGroupGradedAlgebra.projective; haveI := h.toIsGroupGradedAlgebra.finite
  haveI : Module.Projective K L := Module.Projective.of_equiv h.toIsGroupGradedAlgebra.decomposition
  haveI : Module.Finite K L := Module.Finite.equiv h.toIsGroupGradedAlgebra.decomposition
  haveI := h.isPerfPair
  TensorProduct.comm K L L (TensorProduct.map
    (LinearMap.flip h.toIsGroupGradedAlgebra.regularTraceForm).toPerfPair.symm.toLinearMap
    LinearMap.id
    ((dualTensorHomEquiv K L L).symm LinearMap.id))

/-- The canonical element `bα = Σᵢ pᵢ ⊗ qᵢ ∈ Lα ⊗ L_{α⁻¹}`: the `(α, α⁻¹)` component of the
copairing of `η`.
See more: turaev-hqft-dimension-2-group-algebras, §9.1, unnumbered.
Catalogue: qt-def-center-of-a-crossed-group-graded-algebra-turaev-s-center,
qt-con-canonical-element-b-its-trace-b-and-the-homomorphism-for-a-n. -/
def canonicalElement (h : IsNonDegenerateAlgebra 𝒜) (α : π) : 𝒜 α ⊗[K] 𝒜 α⁻¹ :=
  TensorProduct.map (h.toIsGroupGradedAlgebra.decompose α)
    (h.toIsGroupGradedAlgebra.decompose α⁻¹) h.copairing

/-- The homomorphism `ψα : L → L`, `ψα (a) = Σᵢ pᵢ a qᵢ` for `bα = Σᵢ pᵢ ⊗ qᵢ`.
See more: turaev-hqft-dimension-2-group-algebras, §9.1, unnumbered.
Catalogue: qt-def-center-of-a-crossed-group-graded-algebra-turaev-s-center,
qt-con-canonical-element-b-its-trace-b-and-the-homomorphism-for-a-n. -/
def conjHom (h : IsNonDegenerateAlgebra 𝒜) (α : π) : L →ₗ[K] L :=
  TensorProduct.lift
    ((LinearMap.llcomp K L L L).compl₁₂ (LinearMap.mul K L) (LinearMap.mul K L).flip)
    (TensorProduct.map (𝒜 α).subtype (𝒜 α⁻¹).subtype (h.canonicalElement α))

end IsNonDegenerateAlgebra

/-- The piece `Pα = ⊕ω L_{ωαω⁻¹}` of `P = π → L`, the sum over `ω ∈ π` of the copies `Lω` of
`L` regraded by `(Lω)α = L_{ωαω⁻¹}`.
See more: turaev-hqft-dimension-2-group-algebras, §9.1, unnumbered.
Catalogue: qt-def-center-of-a-crossed-group-graded-algebra-turaev-s-center,
qt-con-l-pushforward-of-l-along-conjugation-by-and-p-l. -/
def GroupGrading.conjugatePiece (𝒜 : π → Submodule K L) (α : π) : Submodule K (π → L) :=
  Submodule.pi Set.univ fun ω => 𝒜 (ω * α * ω⁻¹)

namespace IsNonDegenerateAlgebra

variable [Fintype π]

/-- `Ψβ : P → P`, the block matrix `[ψ_{ω'βω⁻¹}]`: `(Ψβ x)_{ω'} = Σω ψ_{ω'βω⁻¹} (x_ω)`.
See more: turaev-hqft-dimension-2-group-algebras, §9.1, unnumbered.
Catalogue: qt-def-center-of-a-crossed-group-graded-algebra-turaev-s-center,
qt-con-p-p-and-1-as-an-orthogonal-projection-onto-a-submodule-c-of. -/
def centerMap (h : IsNonDegenerateAlgebra 𝒜) (β : π) : Module.End K (π → L) :=
  LinearMap.pi fun ω' => ∑ ω, h.conjHom (ω' * β * ω⁻¹) ∘ₗ LinearMap.proj ω

/-- The inner product of `P = π → L`: `(x, y) ↦ Σω η (x_ω, y_ω)`.
See more: turaev-hqft-dimension-2-group-algebras, §9.1, unnumbered.
Catalogue: qt-def-center-of-a-crossed-group-graded-algebra-turaev-s-center. -/
def centerForm (h : IsNonDegenerateAlgebra 𝒜) : LinearMap.BilinForm K (π → L) :=
  ∑ ω, h.toIsGroupGradedAlgebra.regularTraceForm.compl₁₂ (LinearMap.proj ω) (LinearMap.proj ω)

/-- The piece `Cα = Ψ₁ (Pα)` of the π-center `C = ⊕α Cα ⊆ P` of a non-degenerate π-algebra. The
π-center is `GroupGrading.restrict h.centerPiece` on `GroupGrading.carrier h.centerPiece`, with
`centerForm` and `β ↦ Ψβ|_C`; that `Ψ₁` is a projection, `C` a subalgebra and these data a
crossed π-algebra is a theorem, not part of the definition. For trivial π, `C = Z(L)`.
See more: turaev-hqft-dimension-2-group-algebras, §9.1, unnumbered.
Catalogue: qt-def-center-of-a-crossed-group-graded-algebra-turaev-s-center. -/
def centerPiece (h : IsNonDegenerateAlgebra 𝒜) (α : π) : Submodule K (π → L) :=
  (GroupGrading.conjugatePiece 𝒜 α).map (h.centerMap 1)

end IsNonDegenerateAlgebra

namespace GroupGrading

/-- The algebra `End_K (π → W)` in which the π-algebras of §10.2 act faithfully, as a type carrying
only its ring and `K`-algebra structures: its `K`-module structure is the one derived from the
algebra (`Algebra.toModule`), which is the one `GroupGrading.carrier`, `GroupGrading.restrict` and
`IsGroupGradedAlgebra` use.
See more: turaev-hqft-dimension-2-group-algebras, §10.2, direct-sum construction.
See more: turaev-hqft-dimension-2-group-algebras, §10.2, tensor-product construction (unnumbered).
Catalogue: qt-con-algebra-of-hom-spaces-attached-to-a-group-action-on-a-finite,
qt-con-algebra-of-tensor-hom-spaces-attached-to-a-group-action-on-a. -/
def ShiftAmbient (K π W : Type*) [CommRing K] [AddCommGroup W] [Module K W] : Type _ :=
  Module.End K (π → W)

variable (W : Type*) [AddCommGroup W] [Module K W]

omit [Group π] in
/-- The ring structure of `ShiftAmbient K π W`: composition of endomorphisms of `π → W`.
See more: turaev-hqft-dimension-2-group-algebras, §10.2, direct-sum construction.
Catalogue: qt-con-algebra-of-hom-spaces-attached-to-a-group-action-on-a-finite,
qt-con-algebra-of-tensor-hom-spaces-attached-to-a-group-action-on-a. -/
instance : Ring (ShiftAmbient K π W) := inferInstanceAs (Ring (Module.End K (π → W)))

omit [Group π] in
/-- The `K`-algebra structure of `ShiftAmbient K π W`, that of `End_K (π → W)`.
See more: turaev-hqft-dimension-2-group-algebras, §10.2, direct-sum construction.
Catalogue: qt-con-algebra-of-hom-spaces-attached-to-a-group-action-on-a-finite,
qt-con-algebra-of-tensor-hom-spaces-attached-to-a-group-action-on-a. -/
instance : Algebra K (ShiftAmbient K π W) := inferInstanceAs (Algebra K (Module.End K (π → W)))

/-- The operator `F ↦ (γ ↦ A (F (α⁻¹ γ)))` on `π → W` of an endomorphism `A` of `W`.
See more: turaev-hqft-dimension-2-group-algebras, §10.2, direct-sum construction.
See more: turaev-hqft-dimension-2-group-algebras, §10.2, tensor-product construction (unnumbered).
Catalogue: qt-con-algebra-of-hom-spaces-attached-to-a-group-action-on-a-finite,
qt-con-algebra-of-tensor-hom-spaces-attached-to-a-group-action-on-a. -/
def shiftOp (α : π) : Module.End K W →ₗ[K] ShiftAmbient K π W where
  toFun A := (A.compLeft π ∘ₗ LinearMap.funLeft K W (α⁻¹ * ·) : Module.End K (π → W))
  map_add' _ _ := LinearMap.ext fun _ => rfl
  map_smul' _ _ := LinearMap.ext fun _ => rfl

variable {S : Type*} [Fintype S] [DecidableEq S] [MulAction π S]
  (V : S → Type*) [∀ s, AddCommGroup (V s)] [∀ s, Module K (V s)]

/-- `a = (aₛ)ₛ ∈ Lα = ⊕ₛ Hom(Vₛ, V_{αs})` as an operator on `π → Πₛ Vₛ`: `ã = ⊕ₛ aₛ`, shifted.
See more: turaev-hqft-dimension-2-group-algebras, §10.2, direct-sum construction.
Catalogue: qt-con-algebra-of-hom-spaces-attached-to-a-group-action-on-a-finite. -/
def homOp (α : π) : (∀ s, V s →ₗ[K] V (α • s)) →ₗ[K] ShiftAmbient K π (∀ s, V s) :=
  shiftOp (∀ s, V s) α ∘ₗ ∑ s, LinearMap.lcomp K (∀ t, V t) (LinearMap.proj (φ := V) s) ∘ₗ
    LinearMap.llcomp K (V s) (V (α • s)) (∀ t, V t) (LinearMap.single K V (α • s)) ∘ₗ
      LinearMap.proj (φ := fun s => V s →ₗ[K] V (α • s)) s

/-- The piece `Lα = ⊕ₛ Hom(Vₛ, V_{αs})` of the π-algebra of Hom-spaces of a π-set `S`; the
π-algebra is `GroupGrading.restrict (homPiece V)` on `GroupGrading.carrier (homPiece V)`.
See more: turaev-hqft-dimension-2-group-algebras, §10.2, direct-sum construction.
Catalogue: qt-con-algebra-of-hom-spaces-attached-to-a-group-action-on-a-finite. -/
def homPiece (α : π) : Submodule K (ShiftAmbient K π (∀ s, V s)) :=
  LinearMap.range (homOp V α)

/-- `⊗ₛ aₛ ∈ Rα = ⊗ₛ Hom(Vₛ, V_{αs})` as an operator on `π → ⨂ₛ Vₛ`: `⊗ₛ aₛ` then the
reindexing `⨂ₛ V_{αs} ≅ ⨂ₜ Vₜ` along `s ↦ α s`, shifted.
See more: turaev-hqft-dimension-2-group-algebras, §10.2, tensor-product construction (unnumbered).
Catalogue: qt-con-algebra-of-tensor-hom-spaces-attached-to-a-group-action-on-a. -/
def tensorHomOp (α : π) :
    (⨂[K] s, (V s →ₗ[K] V (α • s))) →ₗ[K] ShiftAmbient K π (⨂[K] s, V s) :=
  shiftOp (⨂[K] s, V s) α ∘ₗ
    (PiTensorProduct.lift (PiTensorProduct.mapMultilinear K V fun s => V (α • s))).compr₂
      (PiTensorProduct.reindex K V (MulAction.toPerm α).symm).symm.toLinearMap

/-- The piece `Rα = ⊗ₛ Hom(Vₛ, V_{αs})` of the π-algebra of tensor Hom-spaces of a π-set `S`; the
π-algebra is `GroupGrading.restrict (tensorHomPiece V)` on `GroupGrading.carrier`.
See more: turaev-hqft-dimension-2-group-algebras, §10.2, tensor-product construction (unnumbered).
Catalogue: qt-con-algebra-of-tensor-hom-spaces-attached-to-a-group-action-on-a. -/
def tensorHomPiece (α : π) : Submodule K (ShiftAmbient K π (⨂[K] s, V s)) :=
  LinearMap.range (tensorHomOp V α)

/-- The action of π on `A` by the algebra automorphisms `φ α`, as Mathlib's `MulSemiringAction`;
with it (and the `SMulCommClass π K A` it satisfies, `φ α` being `K`-linear) Mathlib's
`SkewMonoidAlgebra A π` is the `K`-algebra `L = ⊕α Aα` of §10.1, with
`single α a * single β b = single (α β) (a · φ α b)`.
See more: turaev-hqft-dimension-2-group-algebras, §10.1.
Catalogue: qt-con-biangular-group-algebra-from-a-group-of-algebra-automorphism. -/
abbrev skewAction {A : Type*} [Ring A] [Algebra K A] (φ : π →* A ≃ₐ[K] A) :
    MulSemiringAction π A :=
  MulSemiringAction.compHom A φ

variable (K) in
/-- The piece `Lα = A α = {single α a}` of the π-algebra `SkewMonoidAlgebra A π` of §10.1 (the
range of the degree-`α` single); the grading does not depend on the action.
See more: turaev-hqft-dimension-2-group-algebras, §10.1.
Catalogue: qt-con-biangular-group-algebra-from-a-group-of-algebra-automorphism. -/
def skewPiece (A : Type*) [AddCommGroup A] [Module K A] (α : π) :
    Submodule K (SkewMonoidAlgebra A π) :=
  LinearMap.range (SkewMonoidAlgebra.lsingle K α)

end GroupGrading
