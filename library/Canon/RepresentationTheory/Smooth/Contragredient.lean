import Canon.NumberTheory.PAdicHodge.Representation
import Canon.RepresentationTheory.Smooth.Measure
import Mathlib.LinearAlgebra.SesquilinearForm.Basic

open MeasureTheory TensorProduct

universe u

/-- `C_u^∞(G, F)`: the functions `f : G → F` for which some compact open subgroup `K` has
`f(k₁ g k₂) = f(g)` for all `k₁, k₂ ∈ K` and `g ∈ G` (the uniformly locally constant functions),
as the supremum over the compact open `K` of the `K`-bi-invariant functions.
See more: casselman-admissible-representations, §2.1, unnumbered (p. 18).
Catalogue: nt-con-regular-representation.
Catalogue: nt-def-locally-constant-function-spaces-c-g-f-c-u-g-f-c-c-g-f. -/
def uniformSmoothVec (F G : Type*) [Semiring F] [Group G] [TopologicalSpace G] :
    Submodule F (G → F) :=
  ⨆ K : {K : Subgroup G // IsCompact (K : Set G) ∧ IsOpen (K : Set G)},
    { carrier := {f | ∀ k₁ ∈ K.1, ∀ k₂ ∈ K.1, ∀ g, f (k₁ * g * k₂) = f g}
      zero_mem' := fun _ _ _ _ _ => rfl
      add_mem' := fun ha hb k₁ h₁ k₂ h₂ g => by
        rw [Pi.add_apply, Pi.add_apply, ha k₁ h₁ k₂ h₂ g, hb k₁ h₁ k₂ h₂ g]
      smul_mem' := fun c f hf k₁ h₁ k₂ h₂ g => by
        rw [Pi.smul_apply, Pi.smul_apply, hf k₁ h₁ k₂ h₂ g] }

namespace Representation

section Regular

variable (F G : Type*) [CommRing F] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The right regular representation `(R_g f)(x) = f(xg)` of `G` on `C_c^∞(G, F)`.
See more: casselman-admissible-representations, §2.1, unnumbered (p. 18).
Catalogue: nt-con-regular-representation. -/
def smoothRightRegular : Representation F G (smoothCompactSupportVec F G F) where
  toFun g := (LinearMap.funLeft F F (· * g)).restrict fun _ hf =>
    ⟨hf.1.comp_continuous (continuous_mul_const g), hf.2.comp_homeomorph (Homeomorph.mulRight g)⟩
  map_one' := by ext; simp
  map_mul' a b := by ext f x; exact congrArg f.1 (mul_assoc x a b).symm

/-- The left regular representation `(L_g f)(x) = f(g⁻¹x)` of `G` on `C_c^∞(G, F)`.
See more: casselman-admissible-representations, §2.1, unnumbered (p. 18).
Catalogue: nt-con-regular-representation. -/
def smoothLeftRegular : Representation F G (smoothCompactSupportVec F G F) where
  toFun g := (LinearMap.funLeft F F (g⁻¹ * ·)).restrict fun _ hf =>
    ⟨hf.1.comp_continuous (continuous_const_mul g⁻¹),
      hf.2.comp_homeomorph (Homeomorph.mulLeft g⁻¹)⟩
  map_one' := by ext; simp
  map_mul' a b := by ext f x; exact congrArg f.1 (by simp [mul_assoc])

/-- The right regular representation `(R_g f)(x) = f(xg)` of `G` on `C_u^∞(G, F)`: a function
bi-invariant under `K` is sent to one bi-invariant under `K ∩ gKg⁻¹`.
See more: casselman-admissible-representations, §2.1, unnumbered (p. 18).
Catalogue: nt-con-regular-representation. -/
def uniformRightRegular : Representation F G (uniformSmoothVec F G) where
  toFun g := (LinearMap.funLeft F F (· * g)).restrict fun _ hf => by
    refine Submodule.iSup_induction _ (motive := fun f => LinearMap.funLeft F F (· * g) f ∈
      uniformSmoothVec F G) hf (fun K f hf => ?_) (by rw [map_zero]; exact zero_mem _)
      fun _ _ h₁ h₂ => by rw [map_add]; exact add_mem h₁ h₂
    let L := K.1.comap (MulAut.conj g⁻¹).toMonoidHom
    have hL : (L : Set G) = (Homeomorph.mulLeft g⁻¹).trans (Homeomorph.mulRight g) ⁻¹' K.1 := by
      ext; simp [L, mul_assoc]
    have hLo : IsOpen (L : Set G) := hL ▸ K.2.2.preimage (Homeomorph.continuous _)
    refine Submodule.mem_iSup_of_mem ⟨K.1 ⊓ L, ?_, ?_⟩ fun k₁ h₁ k₂ h₂ x => ?_
    · rw [Subgroup.coe_inf]; exact K.2.1.inter_right (L.isClosed_of_isOpen hLo)
    · rw [Subgroup.coe_inf]; exact K.2.2.inter hLo
    · have h₂' : g⁻¹ * k₂ * g ∈ K.1 := by simpa [L] using h₂.2
      have := hf k₁ h₁.1 _ h₂' (x * g)
      simp only [LinearMap.funLeft_apply]
      rw [← this]; congr 1; group
  map_one' := by ext; simp
  map_mul' a b := by ext f x; exact congrArg f.1 (mul_assoc x a b).symm

/-- The left regular representation `(L_g f)(x) = f(g⁻¹x)` of `G` on `C_u^∞(G, F)`: a function
bi-invariant under `K` is sent to one bi-invariant under `K ∩ gKg⁻¹`.
See more: casselman-admissible-representations, §2.1, unnumbered (p. 18).
Catalogue: nt-con-regular-representation. -/
def uniformLeftRegular : Representation F G (uniformSmoothVec F G) where
  toFun g := (LinearMap.funLeft F F (g⁻¹ * ·)).restrict fun _ hf => by
    refine Submodule.iSup_induction _ (motive := fun f => LinearMap.funLeft F F (g⁻¹ * ·) f ∈
      uniformSmoothVec F G) hf (fun K f hf => ?_) (by rw [map_zero]; exact zero_mem _)
      fun _ _ h₁ h₂ => by rw [map_add]; exact add_mem h₁ h₂
    let L := K.1.comap (MulAut.conj g⁻¹).toMonoidHom
    have hL : (L : Set G) = (Homeomorph.mulLeft g⁻¹).trans (Homeomorph.mulRight g) ⁻¹' K.1 := by
      ext; simp [L, mul_assoc]
    have hLo : IsOpen (L : Set G) := hL ▸ K.2.2.preimage (Homeomorph.continuous _)
    refine Submodule.mem_iSup_of_mem ⟨K.1 ⊓ L, ?_, ?_⟩ fun k₁ h₁ k₂ h₂ x => ?_
    · rw [Subgroup.coe_inf]; exact K.2.1.inter_right (L.isClosed_of_isOpen hLo)
    · rw [Subgroup.coe_inf]; exact K.2.2.inter hLo
    · have h₁' : g⁻¹ * k₁ * g ∈ K.1 := by simpa [L] using h₁.2
      have := hf _ h₁' k₂ h₂.1 (g⁻¹ * x)
      simp only [LinearMap.funLeft_apply]
      rw [← this]; congr 1; group
  map_one' := by ext; simp
  map_mul' a b := by ext f x; exact congrArg f.1 (by simp [mul_assoc])

end Regular

section Field

variable {F : Type u} {G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]

/-- `ρ` is absolutely irreducible: for every field extension `E/F`, the representation
`g ↦ 1 ⊗ ρ(g)` on `E ⊗_F V` is irreducible.
See more: casselman-admissible-representations, §2.1, unnumbered (p. 19).
Catalogue: nt-def-absolutely-irreducible-representation. -/
def IsAbsolutelyIrreducible (ρ : Representation F G V) : Prop :=
  ∀ (E : Type u) [Field E] [Algebra F E], Representation.IsIrreducible
    ((Module.End.baseChangeHom F E V : Module.End F V →* Module.End E (E ⊗[F] V)).comp ρ)

/-- `ρ` is unitary with respect to `ε`: `V` carries a `G`-invariant anisotropic form, Hermitian
with respect to `ε` (`ε(B(v, w)) = B(w, v)`).
See more: casselman-admissible-representations, §2.1, unnumbered (p. 18).
Catalogue: nt-def-unitary-representation. -/
def IsUnitary (ρ : Representation F G V) (ε : F →+* F) : Prop :=
  ∃ B : V →ₛₗ[ε] V →ₗ[F] F, B.IsSymm ∧ (∀ v, B v v = 0 → v = 0) ∧
    ∀ g v w, B (ρ g v) (ρ g w) = B v w

/-- `V(K)`, the span of the vectors `π(k) v - v` (`k ∈ K`, `v ∈ V`): the kernel of `P^K`.
See more: casselman-admissible-representations, §2.1, unnumbered (p. 20).
Catalogue: nt-con-averaging-projection-p-k-and-its-complement-v-k. -/
def averagingKernel (ρ : Representation F G V) (K : Subgroup G) : Submodule F V :=
  Submodule.span F {w | ∃ k ∈ K, ∃ v, w = ρ k v - v}

/-- The averaging operator `P^K v = meas(K)⁻¹ ∫_K π(k) v dk`, written as the orbit average
`|K·v|⁻¹ Σ_{w ∈ K·v} w` (for smooth `v` and compact open `K`, the fibre of `k ↦ π(k) v` over each
`w ∈ K·v` has measure `meas(K) / |K·v|`), over a field of characteristic `0`.
See more: casselman-admissible-representations, §2.1, unnumbered (p. 20).
Catalogue: nt-con-averaging-projection-p-k-and-its-complement-v-k. -/
noncomputable def averagingProjection [CharZero F] (ρ : Representation F G V) (K : Subgroup G)
    (v : V) : V :=
  ∑ᶠ w ∈ (fun k => ρ k v) '' K, (((fun k => ρ k v) '' K).ncard : F)⁻¹ • w

end Field

section Complex

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [TopologicalSpace G]
  (ρ : Representation ℂ G V)

/-- The annihilator `U^⊥ = {ṽ ∈ V~ : ṽ(x) = 0 for all x ∈ U}` of a subset `U ⊆ V` in the smooth
dual.
See more: casselman-admissible-representations, §2.1, unnumbered, p. 22.
Catalogue: nt-def-annihilator-orthogonal-complement-of-a-subspace. -/
def smoothAnnihilator (U : Set V) : Submodule ℂ ρ.smoothDual where
  carrier := {l | ∀ x ∈ U, (l : Module.Dual ℂ V) x = 0}
  zero_mem' _ _ := rfl
  add_mem' {a b} ha hb x hx := by
    rw [Submodule.coe_add, LinearMap.add_apply, ha x hx, hb x hx, add_zero]
  smul_mem' c l hl x hx := by
    rw [Submodule.coe_smul, LinearMap.smul_apply, hl x hx, smul_zero]

/-- The canonical pairing `⟨v, ṽ⟩ = ṽ(v)` between `V` and its smooth dual `V~`.
See more: casselman-admissible-representations, §2.5, unnumbered, p. 28.
Catalogue: nt-def-canonical-evaluation-pairing. -/
def smoothPairing : V →ₗ[ℂ] ρ.smoothDual →ₗ[ℂ] ℂ :=
  ρ.smoothDual.subtype.flip

/-- The matrix coefficient `c_{v,ṽ}(g) = ⟨π(g) v, ṽ⟩` of `v ∈ V` and `ṽ ∈ V~`.
See more: casselman-admissible-representations, §2.5, unnumbered, p. 28.
See more: clay-harmonic-analysis-trace-formula, Introduction, (0.0.3).
Catalogue: nt-def-matrix-coefficient. -/
def smoothMatrixCoeff (v : V) (l : ρ.smoothDual) : G → ℂ :=
  fun g => ρ.smoothPairing (ρ g v) l

end Complex

@[simp]
theorem twist_apply {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    (ρ : Representation F G V) (χ : G →* Fˣ) (g : G) : ρ.twist χ g = (χ g : F) • ρ g :=
  rfl

@[simp]
theorem smoothPairing_apply {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V]
    [Module ℂ V] (ρ : Representation ℂ G V) (v : V) (l : ρ.smoothDual) :
    ρ.smoothPairing v l = (l : Module.Dual ℂ V) v :=
  rfl

end Representation
