import Canon.RepresentationTheory.GeometricLanglands.CriticalLevel.Pfaffian
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.Ring.Rat
import Mathlib.Algebra.Lie.TraceForm

universe u

open TensorProduct CategoryTheory.MonoidalCategory

namespace LieAlgebra.Sanity

variable {k 𝔤 : Type u} [CommRing k] [LieRing 𝔤] [LieAlgebra k 𝔤]

/-- Along `x ↦ x ⊗ a`, the canonical form on `𝔤 ⊗ β^{1/2}` restricts to the form
`σ(a ⊗ a) ∈ β`: a basis vector of `β^{1/2}` recovers the non-canonical choice of form. -/
theorem canonicalForm_comp_tmul (s : SquareRoot (ModuleCat.of k (invariantSymmForms k 𝔤)))
    (a : s.root) :
    (canonicalForm k 𝔤 s).comp ((TensorProduct.mk k 𝔤 s.root).flip a)
        ((TensorProduct.mk k 𝔤 s.root).flip a) =
      ((s.iso.hom.hom (a ⊗ₜ[k] a) : invariantSymmForms k 𝔤) : LinearMap.BilinForm k 𝔤) := by
  ext x y
  rfl

/-- `ad x ⊗ id` is skew for the canonical form on `𝔤 ⊗ β^{1/2}`: `𝔤` acts orthogonally, so `G`
maps to `SO(𝔤 ⊗ β^{1/2})`, as §4.6.20 needs. -/
theorem canonicalForm_ad_skew (s : SquareRoot (ModuleCat.of k (invariantSymmForms k 𝔤)))
    (x : 𝔤) (v w : 𝔤 ⊗[k] s.root) :
    canonicalForm k 𝔤 s (LinearMap.rTensor s.root (LieAlgebra.ad k 𝔤 x) v) w =
      -canonicalForm k 𝔤 s v (LinearMap.rTensor s.root (LieAlgebra.ad k 𝔤 x) w) := by
  induction v using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply, neg_zero]
  | add v v' hv hv' => simp only [map_add, LinearMap.add_apply, hv, hv', neg_add]
  | tmul y a =>
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero, neg_zero]
    | add w w' hw hw' => simp only [map_add, hw, hw', neg_add]
    | tmul z b =>
      obtain ⟨-, hinv⟩ := (s.iso.hom.hom (a ⊗ₜ[k] b) : invariantSymmForms k 𝔤).2
      simp only [LinearMap.rTensor_tmul, LieAlgebra.ad_apply]
      exact hinv x y z

/-- The Killing form (the trace form of the adjoint representation) is invariant and symmetric,
so it lies in `β`: for `𝔤` simple it spans the line `β` (§4.4.5). -/
theorem killingForm_mem : killingForm k 𝔤 ∈ invariantSymmForms k 𝔤 :=
  ⟨LinearMap.BilinForm.isSymm_iff.mpr (LieModule.traceForm_isSymm k 𝔤 𝔤),
    LieModule.traceForm_lieInvariant k 𝔤 𝔤⟩

/-- Degenerate case: for `𝔤 = 0` the space `β` is zero. -/
theorem invariantSymmForms_eq_bot_of_subsingleton [Subsingleton 𝔤] :
    invariantSymmForms k 𝔤 = ⊥ :=
  (Submodule.eq_bot_iff _).mpr fun Φ _ => LinearMap.ext fun x => LinearMap.ext fun y => by
    simp only [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]

/-- When `β^{1/2}` is a line, the canonical form on `𝔤 ⊗ β^{1/2}` is symmetric: `a ⊗ b = b ⊗ a`
in `β^{1/2} ⊗ β^{1/2}`, and each `σ(a ⊗ b) ∈ β` is symmetric. -/
theorem canonicalForm_isSymm {k 𝔤 : Type u} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤]
    (s : SquareRoot (ModuleCat.of k (invariantSymmForms k 𝔤)))
    (hs : Module.finrank k s.root = 1) :
    (canonicalForm k 𝔤 s).IsSymm := by
  obtain ⟨e, -, he⟩ := finrank_eq_one_iff'.mp hs
  have hcomm : ∀ a b : s.root, a ⊗ₜ[k] b = b ⊗ₜ[k] a := fun a b => by
    obtain ⟨c, rfl⟩ := he a
    obtain ⟨d, rfl⟩ := he b
    rw [smul_tmul_smul, smul_tmul_smul, mul_comm]
  refine LinearMap.BilinForm.isSymm_def.mpr fun v w => ?_
  induction v using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add v v' hv hv' => simp only [map_add, LinearMap.add_apply, hv, hv']
  | tmul x a =>
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add w w' hw hw' => simp only [map_add, LinearMap.add_apply, hw, hw']
    | tmul y b =>
      change ((s.iso.hom.hom (a ⊗ₜ[k] b) : invariantSymmForms k 𝔤) :
          LinearMap.BilinForm k 𝔤) x y =
        ((s.iso.hom.hom (b ⊗ₜ[k] a) : invariantSymmForms k 𝔤) : LinearMap.BilinForm k 𝔤) y x
      rw [hcomm a b]
      exact (s.iso.hom.hom (b ⊗ₜ[k] a)).2.1.eq x y

end LieAlgebra.Sanity

namespace LieAlgebra.Sanity.Example

attribute [local instance] LieRing.ofAssociativeRing

/-- The form `Φ(u, v) = u₁ v₂` on `ℚ × ℚ`: invariant for the abelian bracket, not symmetric. -/
noncomputable def offDiagForm : LinearMap.BilinForm ℚ (ℚ × ℚ) :=
  (LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.fst ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ)

/-- A non-symmetric form on the abelian Lie algebra `ℚ × ℚ` is not in `β`. -/
theorem offDiagForm_not_mem : offDiagForm ∉ invariantSymmForms ℚ (ℚ × ℚ) := by
  rintro ⟨hs, -⟩
  have h := hs.eq (1, 0) (0, 1)
  change (1 : ℚ) * 1 = 0 * 0 at h
  norm_num at h

end LieAlgebra.Sanity.Example

namespace AlgebraicGeometry.AffineGrassmannian.Sanity

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H] {R : Type u}
  [CommRing R] [Algebra k R] {Z : Type u} [CommGroup Z]

/-- The function `g G(O) ↦ ψ(z)(g)` on `GR` is a `ψ(z)`-eigenfunction for the left action of
`G(K)`: `f(g x) = ψ(z)(g) f(x)`. -/
theorem zCharacterFunctions_smul (ψ : Z →* (LoopGroup k H R →* Rˣ))
    (hψ : ∀ z, (ArcGroup.toLoopGroup k H R).range ≤ (ψ z).ker) (z : Z) (g : LoopGroup k H R)
    (x : AffineGrassmannian k H R) :
    zCharacterFunctions k H ψ hψ z (g • x) = ψ z g * zCharacterFunctions k H ψ hψ z x := by
  refine QuotientGroup.induction_on x fun h => ?_
  rw [MulAction.Quotient.smul_mk]
  exact map_mul (ψ z) g h

/-- The embedding `Hom(G(K), G_m) ↪ H⁰(GR, O^*)` is injective: `zCharacterFunctions` determines
`ψ`. -/
theorem zCharacterFunctions_injective (ψ ψ' : Z →* (LoopGroup k H R →* Rˣ))
    (hψ : ∀ z, (ArcGroup.toLoopGroup k H R).range ≤ (ψ z).ker)
    (hψ' : ∀ z, (ArcGroup.toLoopGroup k H R).range ≤ (ψ' z).ker)
    (h : zCharacterFunctions k H ψ hψ = zCharacterFunctions k H ψ' hψ') : ψ = ψ' :=
  MonoidHom.ext fun z => MonoidHom.ext fun g =>
    congrFun (DFunLike.congr_fun h z) (QuotientGroup.mk g : AffineGrassmannian k H R)

/-- When `ψ(z)(g) = χ_{[g]}(z)` for the character `χ_{[g]} ∈ Z^∨` of the component of `g G(O)`,
(235) is `zAction`, `z ↦ f_z⁻¹`. -/
theorem zActionOfCharacters_eq_zAction (ψ : Z →* (LoopGroup k H R →* Rˣ))
    (hψ : ∀ z, (ArcGroup.toLoopGroup k H R).range ≤ (ψ z).ker)
    (c : AffineGrassmannian k H R → (Z →* Rˣ))
    (hc : ∀ z g, ψ z g = c (QuotientGroup.mk g : AffineGrassmannian k H R) z) :
    zActionOfCharacters k H ψ hψ = zAction k H c :=
  MonoidHom.ext fun z => funext fun x => QuotientGroup.induction_on x fun g => by
    change (ψ z g)⁻¹ = (c (QuotientGroup.mk g : AffineGrassmannian k H R) z)⁻¹
    rw [hc]

/-- Through (235), `z ∈ Z` acts on the fibre at `g G(O)` of a line bundle on `GR` by
`ψ(z)(g)⁻¹`. -/
theorem zStructure_zActionOfCharacters_apply (ψ : Z →* (LoopGroup k H R →* Rˣ))
    (hψ : ∀ z, (ArcGroup.toLoopGroup k H R).range ≤ (ψ z).ker) (z : Z)
    (L : AffineGrassmannian k H R → ModuleCat.{u} R) (g : LoopGroup k H R)
    (v : L (QuotientGroup.mk g : AffineGrassmannian k H R)) :
    (CategoryTheory.NatTrans.app (zStructure k H (zActionOfCharacters k H ψ hψ) z) L
        (QuotientGroup.mk g : AffineGrassmannian k H R)).hom v =
      (((ψ z g)⁻¹ : Rˣ) : R) • v :=
  rfl

/-- Degenerate case: the trivial `ψ` (each `ψ(z)` the trivial character) gives the trivial (235). -/
theorem zActionOfCharacters_one :
    zActionOfCharacters k H (1 : Z →* (LoopGroup k H R →* Rˣ)) (fun _ _ _ => rfl) = 1 :=
  MonoidHom.ext fun _ => funext fun x => QuotientGroup.induction_on x fun _ => inv_one

end AlgebraicGeometry.AffineGrassmannian.Sanity
