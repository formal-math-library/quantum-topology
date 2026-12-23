import Canon.RepresentationTheory.GeometricLanglands.Oper.Algebroid
import Canon.RingTheory.HopfAlgebra.OppositeBorel
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.RingTheory.PicardGroup

noncomputable section

universe u v w x

open Function AlgebraicGeometry

section

variable {k : Type u} {A : Type v} [CommRing k] [CommRing A] [Algebra k A]
  {E : Type w} [AddCommGroup E] [Module A E]

/-- An `ℏ`-connection on a `G`-torsor `F` with Atiyah sequence `0 → 𝔤_F → E_F → Θ_X → 0` (anchor
`π`) over a curve (`Θ_X` a line bundle): an `𝒪_X`-linear `∇_ℏ : Θ_X → E_F` with
`π ∘ ∇_ℏ = ℏ · id`. At `ℏ = 1`, a connection; Frenkel's `h`-connection `h∂_t + A(t)` on the disc.
See more: beilinson-drinfeld-hitchin, §3.1.14, unnumbered.
See more: frenkel-langlands-loop-groups, §8.2.6, p. 244, prose.
Catalogue: rt-def-connection-g-torsor.
Catalogue: rt-def-h-oper-h-connection. -/
structure HConnection (π : E →ₗ[A] Derivation k A A) [Module.Invertible A (Derivation k A A)]
    (ℏ : k) where
  /-- The `𝒪_X`-linear map `∇_ℏ : Θ_X → E_F`. -/
  toLinearMap : Derivation k A A →ₗ[A] E
  anchor_comp : π ∘ₗ toLinearMap = algebraMap k A ℏ • LinearMap.id

end

namespace ComplementaryLemmas

variable {k : Type u} {A : Type v} {P : Type w} {H : Type x} [CommRing k] [CommRing A]
  [Algebra k A] [CommRing P] [Algebra k P] [Algebra A P] [IsScalarTower k A P] [CommRing H]
  [HopfAlgebra k H] (F : AffineTorsor k A P H)

/-- The Atiyah algebroid `E_F` of a torsor `F` over `X = Spec A`, as a module over `A`.
See more: beilinson-drinfeld-hitchin, §3.1.14, unnumbered.
Catalogue: rt-def-oper. -/
def atiyahModule : Submodule A (Derivation k P P) where
  carrier := Derivation.atiyahAlgebroid F
  add_mem' := add_mem
  zero_mem' := zero_mem _
  smul_mem' a D hD := ⟨fun r => by
      obtain ⟨b, hb⟩ := hD.1 r
      exact ⟨a * b, by rw [map_mul, hb, Derivation.smul_apply, Algebra.smul_def]⟩, fun p => by
      have : ((a • D : Derivation k P P) : P →ₗ[k] P) =
        (LinearMap.lsmul A P a).restrictScalars k ∘ₗ (D : P →ₗ[k] P) := rfl
      rw [Derivation.smul_apply, map_smul, hD.2, this, LinearMap.rTensor_comp, LinearMap.comp_apply]
      generalize (D : P →ₗ[k] P).rTensor H (F.coaction p) = x
      induction x with
      | zero => simp only [smul_zero, map_zero]
      | add x y hx hy => rw [smul_add, hx, hy, map_add]
      | tmul x y => rfl⟩

/-- The anchor `E_F → Θ_X`, as a map of modules over `A`.
See more: beilinson-drinfeld-hitchin, §3.1.14, unnumbered.
Catalogue: rt-def-oper. -/
def atiyahModuleAnchor : atiyahModule F →ₗ[A] Derivation k A A :=
  have := F.faithfullyFlat
  have inj := FaithfulSMul.algebraMap_injective A P
  have spec (D : atiyahModule F) (a : A) : algebraMap A P (Derivation.atiyahAnchor F D a) =
      (D : Derivation k P P) (algebraMap A P a) := (D.2.1 a).choose_spec
  { toFun D := Derivation.atiyahAnchor F D
    map_add' D D' := Derivation.ext fun a => inj <| by
      rw [spec, Derivation.add_apply, map_add, spec, spec]
      rfl
    map_smul' b D := Derivation.ext fun a => inj <| by
      rw [spec, RingHom.id_apply, Derivation.smul_apply, smul_eq_mul, map_mul, spec,
        ← Algebra.smul_def]
      rfl }

/-- The closed subscheme `F_B = Spec P/J` of the torsor `F = Spec P` is a reduction of `F` to the
closed subgroup `B = Spec H/I` of `G = Spec H`.
See more: beilinson-drinfeld-hitchin, §3.1.2, unnumbered.
Catalogue: rt-def-oper. -/
def IsReduction (I : Ideal H) (J : Ideal P) : Prop :=
  ∃ (PB : Type w) (HB : Type x) (_ : CommRing PB) (_ : Algebra k PB) (_ : Algebra A PB)
    (_ : IsScalarTower k A PB) (_ : CommRing HB) (_ : HopfAlgebra k HB) (R : F.Reduction PB HB),
    RingHom.ker R.q = J ∧ RingHom.ker R.π = I

variable (J : Ideal P)

/-- The Atiyah algebroid `E_{F_B} ⊆ E_F` of a reduction `F_B = Spec P/J`: the symmetries of `F` that
preserve `F_B`.
See more: beilinson-drinfeld-hitchin, §3.1.14, unnumbered.
Catalogue: rt-def-oper. -/
def reductionModule : Submodule A (Derivation k P P) where
  carrier := {D | D ∈ atiyahModule F ∧ ∀ p ∈ J, D p ∈ J}
  zero_mem' := ⟨zero_mem _, fun _ _ => zero_mem _⟩
  add_mem' h h' := ⟨add_mem h.1 h'.1, fun p hp => add_mem (h.2 p hp) (h'.2 p hp)⟩
  smul_mem' a D h := ⟨Submodule.smul_mem _ a h.1, fun p hp => by
    rw [Derivation.smul_apply, Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (h.2 p hp)⟩

/-- The bundle of Lie algebras `𝔟_F = E_{F_B} ∩ 𝔤_F`: the symmetries of `F` that preserve `F_B` and
fix the base `X`.
See more: beilinson-drinfeld-hitchin, §3.1.2, unnumbered.
Catalogue: rt-def-oper. -/
def borelModule : Submodule A (Derivation k P P) where
  carrier := {D | D ∈ reductionModule F J ∧ ∀ a : A, D (algebraMap A P a) = 0}
  zero_mem' := ⟨zero_mem _, fun _ => rfl⟩
  add_mem' h h' := ⟨add_mem h.1 h'.1, fun a => by
    rw [Derivation.add_apply, h.2, h'.2, add_zero]⟩
  smul_mem' b D h := ⟨Submodule.smul_mem _ b h.1, fun a => by
    rw [Derivation.smul_apply, h.2, smul_zero]⟩

/-- `E^{-1} = E_{F_B} + 𝔤^{-1}_F`: the symmetries of `F` whose brackets with `𝔫_F = [𝔟_F, 𝔟_F]`
preserve `F_B`. For `𝔤` reductive with a Borel subalgebra `𝔟` the elements `x` with `[x, 𝔫] ⊆ 𝔟` are
those of `𝔤^{-1}`, the sum of `𝔟` and the root spaces of the negatives of the simple roots.
See more: beilinson-drinfeld-hitchin, §3.1.1 and §3.1.14, unnumbered.
Catalogue: rt-def-oper. -/
def minusOneModule : Submodule A (Derivation k P P) where
  carrier := {D | D ∈ atiyahModule F ∧ ∀ b ∈ borelModule F J, ∀ c ∈ borelModule F J,
    ⁅D, ⁅b, c⁆⁆ ∈ reductionModule F J}
  zero_mem' := ⟨zero_mem _, fun b _ c _ => by rw [zero_lie]; exact zero_mem _⟩
  add_mem' h h' := ⟨add_mem h.1 h'.1, fun b hb c hc => by
    rw [add_lie]; exact add_mem (h.2 b hb c hc) (h'.2 b hb c hc)⟩
  smul_mem' a D h := ⟨Submodule.smul_mem _ a h.1, fun b hb c hc => by
    have h₀ : ⁅b, c⁆ (algebraMap A P a) = 0 := by
      rw [Derivation.commutator_apply, hb.2, hc.2, map_zero, map_zero, sub_zero]
    have : ⁅a • D, ⁅b, c⁆⁆ = a • ⁅D, ⁅b, c⁆⁆ := Derivation.ext fun p => by
      have h₁ : ⁅b, c⁆ (a • D p) = a • ⁅b, c⁆ (D p) := by
        rw [Algebra.smul_def, Derivation.leibniz, h₀, smul_zero, add_zero, smul_eq_mul,
          ← Algebra.smul_def]
      rw [Derivation.commutator_apply, Derivation.smul_apply, Derivation.smul_apply, h₁,
        Derivation.smul_apply, ← smul_sub, ← Derivation.commutator_apply]
    rw [this]
    exact Submodule.smul_mem _ a (h.2 b hb c hc)⟩

end ComplementaryLemmas

open ComplementaryLemmas

variable {k A P H : Type*} [Field k] [CommRing A] [Algebra k A] [CommRing P] [Algebra k P]
  [Algebra A P] [IsScalarTower k A P] [CommRing H] [HopfAlgebra k H]

/-- A reduction `F_B` of the `G`-torsor `F` over the curve `X = Spec A` to the Borel subgroup
`B = Spec H/I` of the connected reductive group `G = Spec H`, with the line bundles `𝔤^F_{-α}` of
the negatives of the simple roots `α ∈ ι`: the quotient `gr_{-1} 𝔤_F = E^{-1}/E_{F_B}` is their sum.
The line bundle `𝔤^F_{-α}` is given by the kernel of the projection `E^{-1} → 𝔤^F_{-α}`. As `𝔟_F`
acts on the lines `𝔤^F_{-α}` by characters that differ at every point of `X`, there is, for `X`
connected, no other way to write `gr_{-1} 𝔤_F` as a sum of line bundles stable under `𝔟_F`, up to
the names of the summands.
See more: beilinson-drinfeld-hitchin, Definition 3.1.3.
Catalogue: rt-def-oper. -/
structure OperStructure [CharZero k] (F : AffineTorsor k A P H) (I : Ideal H) (ι : Type*) where
  /-- `G` is reductive. -/
  isReductive : HopfAlgebra.IsReductive k H
  /-- `G` is connected. -/
  connected : ConnectedSpace (PrimeSpectrum H)
  /-- `B` is a Borel subgroup of `G`. -/
  isBorel : HopfAlgebra.IsOppositeBorelPair.IsBorel k I
  /-- The ideal of `F_B ⊆ F`. -/
  ideal : Ideal P
  /-- `F_B` is a reduction of `F` to `B`. -/
  isReduction : IsReduction F I ideal
  /-- The kernel of the projection `E^{-1} → 𝔤^F_{-α}`. -/
  rootKernel : ι → Submodule A (Derivation k P P)
  rootKernel_le (i : ι) : rootKernel i ≤ minusOneModule F ideal
  /-- The projection `E^{-1} → 𝔤^F_{-α}` respects the action of `𝔟_F`. -/
  lie_mem (i : ι) : ∀ b ∈ borelModule F ideal, ∀ x ∈ rootKernel i, ⁅b, x⁆ ∈ rootKernel i
  /-- `𝔤^F_{-α}` is a line bundle. -/
  invertible (i : ι) : Module.Invertible A
    (minusOneModule F ideal ⧸ (rootKernel i).submoduleOf (minusOneModule F ideal))
  /-- `gr_{-1} 𝔤_F = E^{-1}/E_{F_B} → ∏_α 𝔤^F_{-α}` is injective. -/
  mem_iff : ∀ x ∈ minusOneModule F ideal, x ∈ reductionModule F ideal ↔ ∀ i, x ∈ rootKernel i
  /-- `gr_{-1} 𝔤_F = E^{-1}/E_{F_B} → ∏_α 𝔤^F_{-α}` is surjective. -/
  exists_sub_mem (x : ι → minusOneModule F ideal) :
    ∃ y ∈ minusOneModule F ideal, ∀ i, y - x i ∈ rootKernel i

namespace OperStructure

variable [CharZero k] {F : AffineTorsor k A P H} {I : Ideal H} {ι : Type*}
  (S : OperStructure F I ι)

/-- `E^{-1} = E_{F_B} + 𝔤^{-1}_F`.
See more: beilinson-drinfeld-hitchin, §3.1.14, unnumbered.
Catalogue: rt-def-g-oper. -/
abbrev minusOne : Submodule A (Derivation k P P) := minusOneModule F S.ideal

/-- The line bundle `𝔤^F_{-α}` of the negative of the simple root `α`.
See more: beilinson-drinfeld-hitchin, §3.1.14, unnumbered.
Catalogue: rt-def-g-oper. -/
abbrev rootLine (i : ι) : Type _ := S.minusOne ⧸ (S.rootKernel i).submoduleOf S.minusOne

/-- The `α`-component `E^{-1} → gr_{-1} 𝔤_F → 𝔤^F_{-α}`.
See more: beilinson-drinfeld-hitchin, §3.1.14, unnumbered.
Catalogue: rt-def-g-oper. -/
def component (i : ι) : S.minusOne →ₗ[A] S.rootLine i := Submodule.mkQ _

end OperStructure

/-- A `G`-ℏ-oper on the `G`-torsor `F` over the curve `X = Spec A`: a reduction `F_B` of `F` to the
Borel subgroup `B = Spec H/I` and an `ℏ`-connection `∇_ℏ` on `F` with (1) `∇_ℏ(Θ_X) ⊆ E^{-1}` and
(2) for each simple root `α` the `α`-component `Θ_X → 𝔤^F_{-α}` of `∇_ℏ` is an isomorphism, that is,
`c(∇)_α` vanishes nowhere. Frenkel's `h`-oper `h∂_t + Σ ψ_i f_i + v` is the case `A = k⟦t⟧` with the
trivial `F_B`.
See more: beilinson-drinfeld-hitchin, §3.1.14, unnumbered.
See more: frenkel-langlands-loop-groups, §8.2.6, p. 244, prose.
Catalogue: rt-def-g-oper.
Catalogue: rt-def-h-oper-h-connection. -/
structure HOper [CharZero k] (F : AffineTorsor k A P H) [Module.Invertible A (Derivation k A A)]
    (I : Ideal H) (ι : Type*) (ℏ : k) extends HConnection (atiyahModuleAnchor F) ℏ where
  /-- The underlying `B`-bundle `F_B`. -/
  bBundle : OperStructure F I ι
  mem_minusOne (ξ : Derivation k A A) : (toLinearMap ξ : Derivation k P P) ∈ bBundle.minusOne
  bijective_component (i : ι) : Bijective fun ξ => bBundle.component i ⟨_, mem_minusOne ξ⟩

/-- A `G`-oper on `F`: an ℏ-oper at `ℏ = 1`, i.e. a `G`-local system `(F, ∇)` with a `B`-reduction
`F_B` satisfying the oper conditions (1)-(2).
See more: beilinson-drinfeld-hitchin, Definition 3.1.3.
See more: frenkel-langlands-loop-groups, Preface, p. vi, prose.
See more: gaitsgory-seminar-notes-2009, §1.6, unnumbered.
See more: beilinson-drinfeld-hitchin, §0.3.
See more: frenkel-gaitsgory-local-geometric-langlands, §1.6, unnumbered.
Catalogue: rt-def-oper. -/
abbrev Oper [CharZero k] (F : AffineTorsor k A P H) [Module.Invertible A (Derivation k A A)]
    (I : Ideal H) (ι : Type*) := HOper F I ι 1

section Linear

variable (k : Type u) (A : Type v) [CommRing k] [CommRing A] [Algebra k A]

/-- A connection `ξ ↦ ∇_ξ` on an `𝒪_X`-module `M` over a curve (`Θ_X` a line bundle):
`𝒪_X`-linear in `ξ`, additive, Leibniz.
See more: beilinson-drinfeld-hitchin, Example 3.1.6.
Catalogue: rt-def-gl-n-oper. -/
structure ModuleConnection [Module.Invertible A (Derivation k A A)] (M : Type w) [AddCommGroup M]
    [Module A M] where
  /-- `∇_ξ`. -/
  toFun : Derivation k A A → M → M
  add_left (ξ η : Derivation k A A) (m : M) : toFun (ξ + η) m = toFun ξ m + toFun η m
  smul_left (a : A) (ξ : Derivation k A A) (m : M) : toFun (a • ξ) m = a • toFun ξ m
  add_right (ξ : Derivation k A A) (m m' : M) : toFun ξ (m + m') = toFun ξ m + toFun ξ m'
  leibniz (ξ : Derivation k A A) (a : A) (m : M) : toFun ξ (a • m) = a • toFun ξ m + ξ a • m

/-- A `GL_n`-oper: a module `E` with connection and a flag `0 = E_0 ⊂ ⋯ ⊂ E_n = E` with invertible
`gr_i`, `∇(E_i) ⊆ E_{i+1} ⊗ ω_X`, and `gr_i ≅ gr_{i+1} ⊗ ω_X` via `∇` for `1 ≤ i ≤ n - 1`.
See more: beilinson-drinfeld-hitchin, Example 3.1.6.
Catalogue: rt-def-gl-n-oper. -/
structure GLOper [Module.Invertible A (Derivation k A A)] (n : ℕ) (M : Type w) [AddCommGroup M]
    [Module A M] extends ModuleConnection k A M where
  /-- The flag, `filt i = E_i`. -/
  filt : ℕ → Submodule A M
  monotone : Monotone filt
  filt_zero : filt 0 = ⊥
  filt_of_le (i : ℕ) : n ≤ i → filt i = ⊤
  gr_invertible (i : ℕ) : i < n →
    Module.Invertible A (filt (i + 1) ⧸ (filt i).comap (filt (i + 1)).subtype)
  transversal (i : ℕ) (ξ : Derivation k A A) (m : M) : m ∈ filt i → toFun ξ m ∈ filt (i + 1)
  nondeg_inj (i : ℕ) : i + 2 ≤ n → ∀ m ∈ filt (i + 1),
    (∀ ξ, toFun ξ m ∈ filt (i + 1)) → m ∈ filt i
  nondeg_surj (i : ℕ) : i + 2 ≤ n → ∀ φ : Derivation k A A →ₗ[A]
    (filt (i + 2) ⧸ (filt (i + 1)).comap (filt (i + 2)).subtype), ∃ m ∈ filt (i + 1),
      ∀ ξ, ∃ h : toFun ξ m ∈ filt (i + 2), φ ξ = Submodule.Quotient.mk ⟨toFun ξ m, h⟩

/-- An `SL_n`-oper: a `GL_n`-oper with a trivialisation `vol` of `det E` (a generator of the
alternating `n`-forms) that is horizontal for `∇`.
See more: beilinson-drinfeld-hitchin, §0.3.
Catalogue: rt-def-sl-n-oper. -/
structure SLOper [Module.Invertible A (Derivation k A A)] (n : ℕ) (M : Type w) [AddCommGroup M]
    [Module A M] extends GLOper k A n M where
  /-- The volume form, dual to `det E ≅ 𝒪_X`. -/
  vol : M [⋀^Fin n]→ₗ[A] A
  vol_generates (φ : M [⋀^Fin n]→ₗ[A] A) : ∃! a : A, φ = a • vol
  vol_horizontal (ξ : Derivation k A A) (m : Fin n → M) :
    ξ (vol m) = ∑ j, vol (update m j (toFun ξ (m j)))

end Linear

end
