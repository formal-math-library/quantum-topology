import Canon.RepresentationTheory.Soergel.Bimodule
import Canon.RepresentationTheory.Soergel.Bimodule.Monoidal
import Canon.RepresentationTheory.Soergel.GradedBimodule
import Mathlib.LinearAlgebra.Quotient.Defs

universe u

open Module TensorProduct CategoryTheory

namespace SymmetricAlgebra

variable (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V]

/-- The grading of `Sym(V)` with `V` in degree 2: the degree-`2n` piece (`n ≥ 0`) is spanned by
the products of `n` elements of `V`; odd and negative degrees are zero.
See more: Elias–Williamson, *Soergel calculus*, §3.4, prose.
Catalogue: rt-con-standard-bimodule. -/
def evenGrading (i : ℤ) : Submodule k (SymmetricAlgebra k V) :=
  if 0 ≤ i ∧ Even i then LinearMap.range (ι k V) ^ (i.toNat / 2) else ⊥

/-- `evenGrading` is multiplicative.
See more: Elias–Williamson, *Soergel calculus*, §3.4, prose.
Catalogue: rt-con-standard-bimodule. -/
instance : SetLike.GradedMonoid (evenGrading k V) where
  one_mem := by
    rw [evenGrading, if_pos ⟨le_rfl, 0, rfl⟩, show (0 : ℤ).toNat / 2 = 0 from rfl, pow_zero]
    exact Submodule.mem_one.2 ⟨1, map_one _⟩
  mul_mem := fun {i j a b} ha hb ↦ by
    unfold evenGrading at ha hb ⊢
    by_cases hi : 0 ≤ i ∧ Even i
    · by_cases hj : 0 ≤ j ∧ Even j
      · rw [if_pos hi] at ha; rw [if_pos hj] at hb
        obtain ⟨⟨hi0, m, rfl⟩, ⟨hj0, n, rfl⟩⟩ := And.intro hi hj
        rw [if_pos ⟨by omega, m + n, by ring⟩, show (m + m + (n + n)).toNat / 2 =
          (m + m).toNat / 2 + (n + n).toNat / 2 by omega, pow_add]
        exact Submodule.mul_mem_mul ha hb
      · rw [if_neg hj, Submodule.mem_bot] at hb; rw [hb, mul_zero]; exact zero_mem _
    · rw [if_neg hi, Submodule.mem_bot] at ha; rw [ha, zero_mul]; exact zero_mem _

/-- `Sym(V) = ⨁ᵢ evenGrading i` (decomposition as in `ExteriorAlgebra.gradedAlgebra`).
See more: Elias–Williamson, *Soergel calculus*, §3.4, prose.
Catalogue: rt-con-standard-bimodule. -/
instance : GradedAlgebra (evenGrading k V) := by
  have mem : ∀ (n : ℕ) y, y ∈ LinearMap.range (ι k V) ^ n → y ∈ evenGrading k V (2 * n) :=
    fun n y hy ↦ by rwa [evenGrading, if_pos ⟨by omega, n, by ring⟩,
      show (2 * (n : ℤ)).toNat / 2 = n by omega]
  let d := lift (DirectSum.lof k ℤ (fun i ↦ evenGrading k V i) 2 ∘ₗ (ι k V).codRestrict _
    fun v ↦ by
      have hv := mem 1 (ι k V v) (by rw [pow_one]; exact LinearMap.mem_range_self _ v)
      simp only [Nat.cast_one, mul_one] at hv
      exact hv)
  refine GradedAlgebra.ofAlgHom _ d (algHom_ext (LinearMap.ext fun v ↦ ?_)) fun i ⟨x, hx⟩ ↦ ?_
  · simp only [LinearMap.coe_comp, LinearMap.coe_coe, AlgHom.coe_comp, Function.comp_apply,
      lift_ι_apply, DirectSum.lof_eq_of, DirectSum.coeAlgHom_of, LinearMap.codRestrict_apply,
      AlgHom.coe_id, id_eq, d]
  have key : ∀ (n : ℕ) y (hy : y ∈ LinearMap.range (ι k V) ^ n) (j : ℤ)
      (hj : y ∈ evenGrading k V j),
      j = 2 * n → d y = DirectSum.of (fun i ↦ evenGrading k V i) j ⟨y, hj⟩ := by
    intro n y hy
    induction hy using Submodule.pow_induction_on_left' with
    | algebraMap r =>
      intro j hj hj2
      rw [AlgHom.commutes, DirectSum.algebraMap_apply]
      exact DirectSum.of_eq_of_gradedMonoid_eq
        (Sigma.subtype_ext (by
          change (0 : ℤ) = j
          simp only [hj2, CharP.cast_eq_zero, mul_zero]) rfl)
    | add a b n ha hb iha ihb =>
      intro j hj hj2
      rw [map_add, iha j (hj2 ▸ mem n a ha) hj2, ihb j (hj2 ▸ mem n b hb) hj2, ← map_add]; rfl
    | mem_mul m hm n a ha ih =>
      intro j hj hj2
      obtain ⟨v, rfl⟩ := hm
      rw [map_mul, ih _ (mem n a ha) rfl]
      simp only [d, lift_ι_apply, LinearMap.comp_apply, DirectSum.lof_eq_of, DirectSum.of_mul_of]
      exact DirectSum.of_eq_of_gradedMonoid_eq
        (Sigma.subtype_ext (by change (2 : ℤ) + 2 * n = j; push_cast at hj2; omega) rfl)
  rw [evenGrading] at hx
  split_ifs at hx with hi
  · obtain ⟨hi0, m, rfl⟩ := hi
    exact key _ x hx _ _ (by omega)
  · rw [Submodule.mem_bot] at hx; subst hx
    exact (map_zero d).trans (map_zero (DirectSum.of (fun i ↦ evenGrading k V i) i)).symm

end SymmetricAlgebra

namespace GradedBimodule

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] {𝒜 : ℤ → Submodule k R}
  [GradedAlgebra 𝒜]

/-- For commutative `R`, a graded bimodule as an `R ⊗ R`-module: `(f ⊗ g) · m = f m g`.
See more: Elias–Williamson, *Soergel calculus*, §3.4, prose.
Catalogue: rt-con-standard-bimodule. -/
noncomputable def commBimod (B : GradedBimodule.{u, u} 𝒜) : ModuleCat.{u} (R ⊗[k] R) :=
  (ModuleCat.restrictScalars (Algebra.TensorProduct.map (AlgHom.id k R)
    (AlgEquiv.toOpposite k R).toAlgHom).toRingHom).obj B.bimod

end GradedBimodule

namespace Bimodule

variable (S R N : Type*) [CommRing S] [AddCommGroup R] [AddCommGroup N] [Module S N]

/-- The additive maps `N → R` with `S` acting through the source: `(s • f)(n) = f(s • n)`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.3, unnumbered.
Catalogue: rt-def-dual-r-bimodule. -/
@[nolint unusedArguments]
def AddDual (S R N : Type*) [CommRing S] [AddCommGroup R] [AddCommGroup N] [Module S N] :
    Type _ := N →+ R

/-- Additive structure of `AddDual`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.3, unnumbered.
Catalogue: rt-def-dual-r-bimodule. -/
instance : AddCommGroup (AddDual S R N) := inferInstanceAs (AddCommGroup (N →+ R))

/-- Evaluation of an element of `AddDual`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.3, unnumbered.
Catalogue: rt-def-dual-r-bimodule. -/
instance : FunLike (AddDual S R N) N R := inferInstanceAs (FunLike (N →+ R) N R)

set_option backward.isDefEq.respectTransparency false in
/-- `(s • f)(n) = f(s • n)`, as in `CharacterModule`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.3, unnumbered.
Catalogue: rt-def-dual-r-bimodule. -/
instance : Module S (AddDual S R N) :=
  Module.compHom (N →+ R) (show S →+* Sᵈᵐᵃ from (RingEquiv.toOpposite S).toRingHom)

end Bimodule

namespace GradedBimodule

variable {k V : Type u} [CommRing k] [AddCommGroup V] [Module k V]

local notation "𝓢" => SymmetricAlgebra k V

/-- The dual `DB = Hom^•_{-R}(B, R)`: the span of the right `R`-linear maps `f : B → R` homogeneous
of some degree `n` (`f(Bᵈ) ⊆ R^{d+n}`), with `(r₁ f r₂)(b) = f(r₁ b r₂)`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.3, unnumbered.
Catalogue: rt-def-dual-r-bimodule. -/
noncomputable def dual (B : GradedBimodule.{u, u} (SymmetricAlgebra.evenGrading k V)) :
    Submodule (𝓢 ⊗[k] 𝓢) (Bimodule.AddDual (𝓢 ⊗[k] 𝓢) 𝓢 B.commBimod) :=
  Submodule.span _ {f | (∀ (r : 𝓢) (m : B.commBimod), f (((1 : 𝓢) ⊗ₜ[k] r) • m) = f m * r) ∧
    ∃ n : ℤ, ∀ (d : ℤ) (m : B.commBimod), m ∈ (B.grading d : Set B.bimod) →
      f m ∈ SymmetricAlgebra.evenGrading k V (d + n)}

/-- The degree-`n` piece `(DB)^n = Hom^n_{-R}(B, R)`: the right `R`-linear additive maps
`f : B → R` homogeneous of degree `n`, `f(Bᵈ) ⊆ R^{d+n}`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.3, unnumbered.
Catalogue: rt-def-dual-r-bimodule. -/
def dualPiece (B : GradedBimodule.{u, u} (SymmetricAlgebra.evenGrading k V)) (n : ℤ) :
    AddSubgroup (Bimodule.AddDual (𝓢 ⊗[k] 𝓢) 𝓢 B.commBimod) where
  carrier := {f | (∀ (r : 𝓢) (m : B.commBimod), f (((1 : 𝓢) ⊗ₜ[k] r) • m) = f m * r) ∧
    ∀ (d : ℤ) (m : B.commBimod), m ∈ (B.grading d : Set B.bimod) →
      f m ∈ SymmetricAlgebra.evenGrading k V (d + n)}
  add_mem' {f g} hf hg := ⟨fun r m ↦ by
      change f _ + g _ = (f m + g m) * r
      rw [hf.1, hg.1, add_mul],
    fun d m hm ↦ add_mem (hf.2 d m hm) (hg.2 d m hm)⟩
  zero_mem' := ⟨fun r m ↦ (zero_mul r).symm, fun d m _ ↦ zero_mem _⟩
  neg_mem' {f} hf := ⟨fun r m ↦ by
      change -f _ = -f m * r
      rw [hf.1, neg_mul],
    fun d m hm ↦ neg_mem (hf.2 d m hm)⟩

end GradedBimodule

namespace CoxeterMatrix.Realization

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type u} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h) {W : Type*} [Group W]
  (cs : CoxeterSystem M W)

local notation "𝓡" => SymmetricAlgebra k (Dual k h)
local notation "𝒜" => SymmetricAlgebra.evenGrading k (Dual k h)

/-- `R_x` as an `R ⊗ Rᵐᵒᵖ`-module: `(f ⊗ op g) · m = f m x(g)`.
See more: Elias–Williamson, *Soergel calculus*, §3.4, prose.
Catalogue: rt-con-standard-bimodule. -/
noncomputable instance (x : W) : Module (𝓡 ⊗[k] 𝓡ᵐᵒᵖ) (P.StandardBimodule cs x) :=
  (Algebra.TensorProduct.productMap (AlgHom.id k 𝓡)
    ((P.polyAction cs x).comp (AlgEquiv.toOpposite k 𝓡).symm.toAlgHom)).toRingHom.toModule

/-- The graded standard bimodule `R_x[ν]`, `(R_x[ν])^i = R^{i+ν}` (ungraded `R_x`: `standardBimod`).
See more: Elias–Williamson, *Soergel calculus*, §3.4, prose.
Catalogue: rt-con-standard-bimodule. -/
noncomputable def gradedStandardBimodule (x : W) (ν : ℤ) : GradedBimodule.{u, u} 𝒜 where
  bimod := ModuleCat.of _ (P.StandardBimodule cs x)
  grading i := (𝒜 (i + ν)).toAddSubgroup
  isGrading := by
    have hI := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1
      (DirectSum.Decomposition.isInternal 𝒜)
    have hx : ∀ i (r : 𝓡), r ∈ 𝒜 i → P.polyAction cs x r ∈ 𝒜 i := fun i r hr ↦ by
      rw [SymmetricAlgebra.evenGrading] at hr ⊢
      split_ifs at hr ⊢
      · have hle : (LinearMap.range (SymmetricAlgebra.ι k (Dual k h))).map
            (P.polyAction cs x).toLinearMap ≤
              LinearMap.range (SymmetricAlgebra.ι k (Dual k h)) := by
          rintro _ ⟨_, ⟨φ, rfl⟩, rfl⟩
          simp only [AlgHom.toLinearMap_apply, polyAction, SymmetricAlgebra.lift_ι_apply,
            LinearMap.comp_apply, LinearMap.mem_range_self]
        have hm := Submodule.mem_map_of_mem (f := (P.polyAction cs x).toLinearMap) hr
        rw [Submodule.map_pow] at hm
        exact pow_le_pow_left' hle _ hm
      · rw [Submodule.mem_bot] at hr ⊢; rw [hr, map_zero]
    refine ⟨?_, fun {i j r m} hr hm ↦ ?_, fun {i j r m} hr hm ↦ ?_⟩
    · have h' : DirectSum.IsInternal fun i ↦ 𝒜 (i + ν) :=
        (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
          ⟨hI.1.comp (add_left_injective ν), ((Equiv.addRight ν).iSup_comp (g := 𝒜)).trans hI.2⟩
      exact h'
    · change r * P.polyAction cs x ((AlgEquiv.toOpposite k 𝓡).symm 1) * (show 𝓡 from m) ∈
        𝒜 (i + j + ν)
      rw [map_one, map_one, mul_one, add_assoc]; exact SetLike.mul_mem_graded hr hm
    · change 1 * P.polyAction cs x r * (show 𝓡 from m) ∈ 𝒜 (j + i + ν)
      rw [one_mul, add_comm j i, add_assoc]; exact SetLike.mul_mem_graded (hx i r hr) hm

/-- `R_x` as an object of the monoidal category `BimodCat k R` of (ungraded) `R`-bimodules.
See more: Elias–Williamson, *Soergel calculus*, §3.4, prose.
Catalogue: rt-con-standard-bimodule. -/
noncomputable def standardBimod (x : W) : BimodCat k 𝓡 :=
  BimodCat.ofModuleCatObj (P.gradedStandardBimodule cs x 0).bimod

/-- `R_w = R_{s₁} ⊗ (R_{s₂} ⊗ ⋯ ⊗ (R_{s_d} ⊗ R))` in `BimodCat k R`, for an expression
`w = (s₁, …, s_d)` (a word in `S`; the empty word gives the unit `R`).
See more: Elias–Williamson, *Soergel calculus*, §3.4, prose.
Catalogue: rt-con-standard-bimodule. -/
noncomputable def exprBimod (w : List B) : BimodCat k 𝓡 :=
  StringDiagram.tensorWord (fun s ↦ P.standardBimod cs (cs.simple s)) w

/-- A graded isomorphism `⊕_{j < n} R_{xⱼ}[νⱼ] ≅ Q`, for an `R ⊗ R`-module `Q` with pieces `Qᵈ`.
See more: Elias–Williamson, *Soergel calculus*, §3.4, prose.
Catalogue: rt-con-standard-bimodule. -/
structure StdDecomposition (Q : Type*) [AddCommGroup Q] [Module (𝓡 ⊗[k] 𝓡) Q]
    (piece : ℤ → Set Q) where
  /-- The number of summands. -/
  n : ℕ
  /-- The elements `xⱼ`. -/
  x : Fin n → W
  /-- The shifts `νⱼ`. -/
  ν : Fin n → ℤ
  /-- The underlying bimodule isomorphism. -/
  equiv : ((j : Fin n) → P.StandardBimodule cs (x j)) ≃ₗ[𝓡 ⊗[k] 𝓡] Q
  /-- It carries `⊕ⱼ R^{d+νⱼ}` onto `Qᵈ`. -/
  map_piece (d : ℤ) : equiv '' {f | ∀ j, (show 𝓡 from f j) ∈ 𝒜 (d + ν j)} = piece d

/-- `StdBim`: graded bimodules isomorphic to finite direct sums of shifted `R_x`.
See more: Elias–Williamson, *Soergel calculus*, §3.4, prose.
Catalogue: rt-con-standard-bimodule. -/
abbrev StdBim : Type _ := ObjectProperty.FullSubcategory fun G : GradedBimodule.{u, u} 𝒜 ↦
  Nonempty (P.StdDecomposition cs G.commBimod fun d ↦ (G.grading d : Set G.bimod))

/-- `StdBim₀`: objects `R_x` (`x ∈ W`), morphisms the degree-0 bimodule maps.
See more: Elias–Williamson, *Soergel calculus*, §3.4, prose, unnumbered.
Catalogue: rt-def-ungraded-category-stdbim0. -/
abbrev StdBim0 : Type _ :=
  InducedCategory (GradedBimodule.{u, u} 𝒜) (P.gradedStandardBimodule cs · 0)

/-- The standard object `Δ_x = R_x[-ℓ(x)]`.
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial
rings*, Notation 5.6.
Catalogue: rt-def-standard-object-x. -/
noncomputable def standardObject (x : W) : GradedBimodule.{u, u} 𝒜 :=
  P.gradedStandardBimodule cs x (-(cs.length x : ℤ))

/-- The costandard object `∇_x = R_x[ℓ(x)]`.
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial
rings*, §5, unnumbered (before Proposition 5.9).
Catalogue: rt-def-costandard-object-x. -/
noncomputable def costandardObject (x : W) : GradedBimodule.{u, u} 𝒜 :=
  P.gradedStandardBimodule cs x (cs.length x)

section Filtration

variable (N : Type*) [AddCommGroup N]
  [Module (SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h)) N]

/-- `Γ^{≥i} N = Γ_{{x | ℓ(x) ≥ i}} N`.
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial
rings*, Definition 5.4.
Catalogue: rt-def-filtered-object. -/
def gammaLengthGE (i : ℤ) : Submodule (𝓡 ⊗[k] 𝓡) N := P.supportSubmodule cs N {x | i ≤ cs.length x}

/-- `Γ^{≤i} N = Γ_{{x | ℓ(x) ≤ i}} N`.
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial
rings*, §5, unnumbered (before Proposition 5.9).
Catalogue: rt-def-filtered-object-2. -/
def gammaLengthLE (i : ℤ) : Submodule (𝓡 ⊗[k] 𝓡) N :=
  P.supportSubmodule cs N {x | (cs.length x : ℤ) ≤ i}

variable {N}

/-- The pieces (images of `V ∩ Nᵈ`) of the subquotient `V / (U ∩ V) ≅ (V + U) / U ⊆ N / U`.
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial
rings*, Definition 5.4.
Catalogue: rt-def-filtered-object. -/
def subquotientPiece (g : ℤ → Set N) (U V : Submodule (𝓡 ⊗[k] 𝓡) N) (d : ℤ) :
    Set (V.map U.mkQ) := {q | ∃ v ∈ V, v ∈ g d ∧ U.mkQ v = (q : N ⧸ U)}

/-- `V / (U ∩ V)` (as `V.map U.mkQ`) is graded-isomorphic to a finite sum of `R_x[ν]`, all `x ∈ S`.
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial
rings*, Definition 5.4.
Catalogue: rt-def-filtered-object. -/
def IsStdSubquotient (g : ℤ → Set N) (U V : Submodule (𝓡 ⊗[k] 𝓡) N) (S : Set W) : Prop :=
  ∃ D : P.StdDecomposition cs _ (subquotientPiece g U V), ∀ j, D.x j ∈ S

/-- The number of summands `R_x[μ]` in a decomposition of `V / (U ∩ V)`, minimised over
decompositions (well defined when the multiplicity is unique; `0` if there is none).
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial
rings*, Notation 5.6.
Catalogue: rt-def-standard-object-x. -/
noncomputable def stdMultiplicity (g : ℤ → Set N) (U V : Submodule (𝓡 ⊗[k] 𝓡) N) (x : W)
    (μ : ℤ) : ℕ :=
  sInf {c | ∃ D : P.StdDecomposition cs _ (subquotientPiece g U V),
    c = Nat.card {j // D.x j = x ∧ D.ν j = μ}}

end Filtration

variable (G : GradedBimodule.{u, u} (SymmetricAlgebra.evenGrading k (Dual k h)))

/-- `G ∈ F_Δ`: `supp G ⊆ Gr(A)` for a finite `A ⊆ W`, and every `Γ^{≥i} G / Γ^{≥i+1} G` is
graded-isomorphic to a finite sum of `R_x[ν]` with `ℓ(x) = i`.
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial
rings*, Definition 5.4.
Catalogue: rt-def-filtered-object. -/
def IsDeltaFiltered : Prop :=
  (∃ A : Finset W, P.supportSubmodule cs G.commBimod (A : Set W) = ⊤) ∧
  ∀ i : ℤ, P.IsStdSubquotient cs (N := G.commBimod) (fun d ↦ (G.grading d : Set G.bimod))
    (P.gammaLengthGE cs G.commBimod (i + 1)) (P.gammaLengthGE cs G.commBimod i)
    {x | (cs.length x : ℤ) = i}

/-- `G ∈ F_∇`: `supp G ⊆ Gr(A)` for a finite `A ⊆ W`, and every `Γ^{≤i} G / Γ^{≤i-1} G` is
graded-isomorphic to a finite sum of `R_x[ν]` with `ℓ(x) = i`.
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial
rings*, §5, unnumbered (before Proposition 5.9).
Catalogue: rt-def-filtered-object-2. -/
def IsNablaFiltered : Prop :=
  (∃ A : Finset W, P.supportSubmodule cs G.commBimod (A : Set W) = ⊤) ∧
  ∀ i : ℤ, P.IsStdSubquotient cs (N := G.commBimod) (fun d ↦ (G.grading d : Set G.bimod))
    (P.gammaLengthLE cs G.commBimod (i - 1)) (P.gammaLengthLE cs G.commBimod i)
    {x | (cs.length x : ℤ) = i}

/-- `(G : Δ_x[ν])`: the multiplicity of `Δ_x[ν] = R_x[ν - ℓ(x)]` in `Γ^{≥ℓ(x)} G / Γ^{>ℓ(x)} G`.
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial
rings*, Notation 5.6.
Catalogue: rt-def-standard-object-x. -/
noncomputable def standardMultiplicity (x : W) (ν : ℤ) : ℕ :=
  P.stdMultiplicity cs (N := G.commBimod) (fun d ↦ (G.grading d : Set G.bimod))
    (P.gammaLengthGE cs G.commBimod (cs.length x + 1)) (P.gammaLengthGE cs G.commBimod
    (cs.length x)) x (ν - cs.length x)

/-- `(G : ∇_x[ν])`: the multiplicity of `∇_x[ν] = R_x[ν + ℓ(x)]` in `Γ^{≤ℓ(x)} G / Γ^{<ℓ(x)} G`.
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial
rings*, §5, unnumbered (before Proposition 5.9).
Catalogue: rt-def-costandard-object-x. -/
noncomputable def costandardMultiplicity (x : W) (ν : ℤ) : ℕ :=
  P.stdMultiplicity cs (N := G.commBimod) (fun d ↦ (G.grading d : Set G.bimod))
    (P.gammaLengthLE cs G.commBimod (cs.length x - 1)) (P.gammaLengthLE cs G.commBimod
    (cs.length x)) x (ν + cs.length x)

/-- `F_Δ`, the full subcategory of `Δ`-filtered graded bimodules.
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial
rings*, Definition 5.4.
Catalogue: rt-def-filtered-object. -/
abbrev DeltaFiltered : Type _ := ObjectProperty.FullSubcategory (P.IsDeltaFiltered cs)

/-- `F_∇`, the full subcategory of `∇`-filtered graded bimodules.
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial
rings*, §5, unnumbered (before Proposition 5.9).
Catalogue: rt-def-filtered-object-2. -/
abbrev NablaFiltered : Type _ := ObjectProperty.FullSubcategory (P.IsNablaFiltered cs)

section Pointwise

variable (N : Type*) [AddCommGroup N]
  [Module (SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h)) N]

/-- `Γ^≤_y N = Γ^{≤y} N / Γ^{<y} N` (Bruhat order), as the image of `Γ^{≤y} N` in `N / Γ^{<y} N`.
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial
rings*, Notation 6.1.
Catalogue: rt-not-pointwise-truncations-y-b-y-b-y-b-special-bimodule. -/
abbrev gammaPointLE (y : W) : Submodule (𝓡 ⊗[k] 𝓡) (N ⧸ P.gammaLT cs N y) :=
  (P.gammaLE cs N y).map (P.gammaLT cs N y).mkQ

/-- `Γ^≥_y N = Γ^{≥y} N / Γ^{>y} N` (Bruhat order), as the image of `Γ^{≥y} N` in `N / Γ^{>y} N`.
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial
rings*, Notation 6.1.
Catalogue: rt-not-pointwise-truncations-y-b-y-b-y-b-special-bimodule. -/
abbrev gammaPointGE (y : W) : Submodule (𝓡 ⊗[k] 𝓡) (N ⧸ P.gammaGT cs N y) :=
  (P.gammaGE cs N y).map (P.gammaGT cs N y).mkQ

/-- `Γ^y N = N / Γ^{≠y} N`.
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial
rings*, Notation 6.1.
Catalogue: rt-not-pointwise-truncations-y-b-y-b-y-b-special-bimodule. -/
abbrev gammaPoint (y : W) : Type _ := N ⧸ P.supportSubmodule cs N {x | x ≠ y}

end Pointwise

end CoxeterMatrix.Realization
