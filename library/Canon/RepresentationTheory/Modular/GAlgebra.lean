import Canon.RepresentationTheory.FiniteGroup.Projective
import Mathlib.Algebra.Ring.Action.ConjAct
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.TwoSidedIdeal.Operations

noncomputable section

open scoped MonoidAlgebra

namespace MonoidHom

variable (M : Type*) [MulOneClass M]

/-- The diagonal embedding `δ : M → M × M`, `δ(g) = (g, g)`; its range is the diagonal subgroup
`δ(G)`. Webb states it for a finite group; any unital magma is allowed here.
See more: webb-finite-group-rep-theory, §12.3, unnumbered, p. 234.
Catalogue: rt-con-diagonal-embedding-2. -/
def diag : M →* M × M := (MonoidHom.id M).prod (MonoidHom.id M)

variable {M} (R : Type*) {A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- The G-algebra underlying an interior G-algebra `u : G → Aˣ`: `g` acts by the inner
automorphism `a ↦ u(g) a u(g)⁻¹`.
See more: webb-finite-group-rep-theory, §12.4, unnumbered, p. 239.
Catalogue: rt-con-g-algebra-underlying-interior-g-algebra. -/
def conjAlgAut (u : M →* Aˣ) : M →* (A ≃ₐ[R] A) :=
  (MulSemiringAction.toAlgAut (ConjAct Aˣ) R A).comp (ConjAct.toConjAct.toMonoidHom.comp u)

end MonoidHom

namespace MonoidAlgebra

variable (R G : Type*) [CommSemiring R] [Group G]

/-- The G-algebra `RG` with `g` acting by conjugation, `ᵍx = g x g⁻¹`: the conjugation G-algebra
of the interior G-algebra `G → (RG)ˣ`, which is the `G × G`-action `(g₁, g₂)x = g₁ x g₂⁻¹`
restricted along the diagonal `δ`.
See more: webb-finite-group-rep-theory, §12.4, unnumbered, p. 238.
Catalogue: rt-con-g-algebra-structure-rg-conjugation. -/
def conjAlgAut : G →* (R[G] ≃ₐ[R] R[G]) := (of R G).toHomUnits.conjAlgAut R

variable {G}

/-- The element `K = Σ_{x ∈ K} x` of `RG` for a finite subgroup `K` (Webb's bold `K`).
See more: webb-finite-group-rep-theory, §8.3, introduced in Lemma 8.3.1 and Proposition 8.3.2, p. 124.
Catalogue: rt-con-averaging-idempotent. -/
def subgroupSum (K : Subgroup G) [Fintype K] : R[G] := ∑ x : K, of R G x

/-- The averaging idempotent `e_K = (1/|K|) Σ_{x ∈ K} x` of `RG`, for a finite subgroup `K`
whose order is invertible in `R` (Webb: `R = k` a field of characteristic prime to `|K|`).
See more: webb-finite-group-rep-theory, §8.3, introduced in Lemma 8.3.1 and Proposition 8.3.2, p. 124.
Catalogue: rt-con-averaging-idempotent. -/
def averagingIdempotent (K : Subgroup G) [Fintype K] [Invertible (Fintype.card K : R)] : R[G] :=
  ⅟(Fintype.card K : R) • subgroupSum R K

variable {R}

/-- The unital ring hom `RG → B`, `x ↦ e x`, onto the block `B = e·RG` (the corner ring, with
unit `e`) of a central idempotent `e`.
See more: webb-finite-group-rep-theory, §12.4, unnumbered, p. 238.
Catalogue: rt-con-rg-interior-g-algebra. -/
def toCorner {e : R[G]} (he : IsIdempotentElem e) (hc : IsMulCentral e) : R[G] →+* he.Corner where
  toFun x := ⟨e * x, x, show e * x * e = e * x by
    rw [mul_assoc, ← (hc.comm x).eq, ← mul_assoc, he.eq]⟩
  map_one' := Subtype.ext (mul_one e)
  map_mul' x y := Subtype.ext <| show e * (x * y) = e * x * (e * y) by
    rw [← mul_assoc, ← mul_assoc, mul_assoc e x e, ← (hc.comm x).eq, ← mul_assoc, he.eq]
  map_zero' := Subtype.ext (mul_zero e)
  map_add' x y := Subtype.ext (mul_add e x y)

/-- The block `B = e·RG` of a central idempotent `e` as an interior G-algebra, `g ↦ e g`: the
interior structure `G → (RG)ˣ` of `RG` carried along `x ↦ e x`.
See more: webb-finite-group-rep-theory, §12.4, unnumbered, p. 238.
Catalogue: rt-con-rg-interior-g-algebra. -/
def blockInterior {e : R[G]} (he : IsIdempotentElem e) (hc : IsMulCentral e) :
    G →* he.Cornerˣ :=
  (Units.map (toCorner he hc : R[G] →* he.Corner)).comp (of R G).toHomUnits

end MonoidAlgebra

namespace Representation

variable {R G V : Type*} [CommSemiring R] [Group G] [AddCommMonoid V] [Module R V]

/-- The G-algebra `End_R(U)` of a representation `ρ`: `(ᵍf)(u) = g f(g⁻¹ u)`, the conjugation
G-algebra of the interior G-algebra `G → End_R(U)ˣ` given by `ρ`.
See more: webb-finite-group-rep-theory, §12.4, unnumbered, p. 238.
Catalogue: rt-con-g-algebra-structure-end-r. -/
def conjAlgAut (ρ : Representation R G V) : G →* (Module.End R V ≃ₐ[R] Module.End R V) :=
  ρ.asGroupHom.conjAlgAut R

end Representation

namespace AlgHom

variable {R G A B : Type*} [CommSemiring R] [Monoid G] [Semiring A] [Semiring B] [Algebra R A]
  [Algebra R B]

/-- An algebra homomorphism `φ : A → B` is a *homomorphism of G-algebras* for the G-algebra
structures `α` on `A` and `β` on `B` when `φ(ᵍa) = ᵍφ(a)` for all `g ∈ G`, `a ∈ A`.
See more: webb-finite-group-rep-theory, §12.4, unnumbered, p. 238.
Catalogue: rt-def-homomorphism-g-algebras. -/
def IsEquivariant (α : G →* (A ≃ₐ[R] A)) (β : G →* (B ≃ₐ[R] B)) (φ : A →ₐ[R] B) : Prop :=
  ∀ (g : G) (a : A), φ (α g a) = β g (φ a)

end AlgHom

section Idempotent

variable {A : Type*} [Semiring A]

/-- An idempotent `e` is *primitive* when it is nonzero and is not the sum `e = f + g` of two
nonzero orthogonal idempotents (`fg = gf = 0`). The zero idempotent is excluded, so that `1_U`
is primitive in `End_A(U)` exactly when `U` is indecomposable (Webb's Corollary 11.1.2).
See more: webb-finite-group-rep-theory, §11.1, unnumbered (within the discussion after
Proposition 11.1.1), p. 189.
Catalogue: rt-def-primitive-idempotent. -/
structure IsPrimitiveIdempotentElem (e : A) : Prop where
  isIdempotentElem : IsIdempotentElem e
  ne_zero : e ≠ 0
  eq_zero_or_eq_zero (f g : A) : IsIdempotentElem f → IsIdempotentElem g → f * g = 0 →
    g * f = 0 → f + g = e → f = 0 ∨ g = 0

/-- A *primitive central idempotent*: `e` lies in the centre `Z(A)` and is a primitive idempotent
of the ring `Z(A)` (it need not be primitive in `A`).
See more: webb-finite-group-rep-theory, p. 41, prose.
Catalogue: rt-def-primitive-central-idempotent-element. -/
def IsPrimitiveCentralIdempotentElem (e : A) : Prop :=
  ∃ h : e ∈ Subsemiring.center A, IsPrimitiveIdempotentElem (⟨e, h⟩ : Subsemiring.center A)

end Idempotent

namespace Representation

variable {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V]
  (ρ : Representation R G V)

/-- The submodule `Σ_{K < H} tr^H_K(U^K)` of `U^H` factored out in the Brauer quotient, `K`
ranging over the proper subgroups of the finite subgroup `H`.
See more: webb-finite-group-rep-theory, §12.5, unnumbered, p. 243.
Catalogue: rt-def-brauer-quotient. -/
def brauerKernel (H : Subgroup G) [Finite H] : Submodule R (invariants (ρ.comp H.subtype)) :=
  ⨆ (K : Subgroup G) (_ : K < H), LinearMap.range (ρ.relativeTrace K H)

/-- The *Brauer quotient* `U(H) = U^H / Σ_{K < H} tr^H_K(U^K)` of an `RG`-module `U` at a finite
subgroup `H`, as an `R`-module. Webb works over a field of characteristic `p`; over a complete
discrete valuation ring his variant also factors out `πU`, which is not done here.
See more: webb-finite-group-rep-theory, §12.5, unnumbered, p. 243.
Catalogue: rt-def-brauer-quotient. -/
abbrev brauerQuotient (H : Subgroup G) [Finite H] : Type _ :=
  invariants (ρ.comp H.subtype) ⧸ ρ.brauerKernel H

/-- The *Brauer morphism* `Br^G_H : U^G → U(H)`, the inclusion `res^G_H : U^G → U^H` followed by
the quotient map onto the Brauer quotient.
See more: webb-finite-group-rep-theory, §12.5, unnumbered, p. 243.
Catalogue: rt-def-brauer-morphism. -/
def brauerMorphism (H : Subgroup G) [Finite H] :
    invariants (ρ.comp (⊤ : Subgroup G).subtype) →ₗ[R] ρ.brauerQuotient H :=
  Submodule.mkQ _ ∘ₗ ρ.resInvariants le_top

end Representation

namespace Representation

variable {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V]
  (ρ : Representation R G V)

/-- Lemma for the Brauer quotient: for `g ∈ N_G(H)`, a linear endomorphism `T` of `U`
that maps `U^H` into itself and satisfies `T(h u) = (g h g⁻¹) T(u)` for `h ∈ H` carries
`tr^H_K(U^K)` into `tr^H_{gKg⁻¹}(U^{gKg⁻¹})`, hence restricts to an endomorphism of
`Σ_{K < H} tr^H_K(U^K)`. The cases used are `T = ρ(g)`, `T = ᵍ(·)` on a G-algebra and, with
`g = 1`, left and right multiplication by a fixed point of a G-algebra.
See more: webb-finite-group-rep-theory, §12.5, unnumbered, p. 243.
Catalogue: rt-def-brauer-quotient. -/
def Aux.brauerKernelRestrict (H : Subgroup G) [Finite H] {g : G}
    (hg : g ∈ Subgroup.normalizer (H : Set G)) (T : V →ₗ[R] V)
    (hT : ∀ h ∈ H, ∀ v, T (ρ h v) = ρ (g * h * g⁻¹) (T v))
    (hH : ∀ v ∈ invariants (ρ.comp H.subtype), T v ∈ invariants (ρ.comp H.subtype)) :
    ρ.brauerKernel H →ₗ[R] ρ.brauerKernel H :=
  have hinv : ρ.brauerKernel H ≤ (ρ.brauerKernel H).comap (T.restrict hH) := by
    refine iSup₂_le fun K hK => ?_
    rintro _ ⟨u, rfl⟩
    rw [Submodule.mem_comap]
    obtain ⟨K', hmem⟩ : ∃ K' : Subgroup G, ∀ x, x ∈ K' ↔ g⁻¹ * x * g ∈ K :=
      ⟨K.comap (MulAut.conj g⁻¹).toMonoidHom, fun x => by
        simp only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]⟩
    have hg₁ := Subgroup.mem_set_normalizer_iff.1 hg
    have hg₂ := Subgroup.mem_set_normalizer_iff''.1 hg
    have hKH : K ≤ H := by order
    have hle : K' ≤ H ↔ K ≤ H :=
      ⟨fun h x hx => (hg₁ x).2
          (h ((hmem _).2 (by rwa [show g⁻¹ * (g * x * g⁻¹) * g = x by group]))),
        fun h x hx => (hg₂ x).2 (h ((hmem x).1 hx))⟩
    have hge : H ≤ K' ↔ H ≤ K :=
      ⟨fun h x hx => by
        simpa only [show g⁻¹ * (g * x * g⁻¹) * g = x by group] using (hmem _).1 (h ((hg₁ x).1 hx)),
        fun h x hx => (hmem x).2 (h ((hg₂ x).1 hx))⟩
    have hu : T u ∈ invariants (ρ.comp K'.subtype) := by
      refine (mem_invariants _ _).2 fun ⟨k, hk⟩ => ?_
      have hk' := (hmem k).1 hk
      have := hT _ (hKH hk') u
      rw [show g * (g⁻¹ * k * g) * g⁻¹ = k by group] at this
      change ρ k (T u) = T u
      rw [← this]
      exact congrArg T ((mem_invariants _ _).1 u.2 ⟨_, hk'⟩)
    let c : H ≃ H :=
      { toFun := fun h => ⟨g * h * g⁻¹, (hg₁ h).1 h.2⟩
        invFun := fun h => ⟨g⁻¹ * h * g, (hg₂ h).1 h.2⟩
        left_inv := fun h => Subtype.ext (by group)
        right_inv := fun h => Subtype.ext (by group) }
    let e : H ⧸ K.subgroupOf H ≃ H ⧸ K'.subgroupOf H := Quotient.congr c fun a b => by
      rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf,
        Subgroup.mem_subgroupOf, hmem]
      have : g⁻¹ * (((c a)⁻¹ * c b : H) : G) * g = ((a⁻¹ * b : H) : G) := by
        change g⁻¹ * ((g * a * g⁻¹)⁻¹ * (g * b * g⁻¹)) * g = (a : G)⁻¹ * b
        group
      rw [this]
    let := (K.subgroupOf H).fintypeQuotientOfFiniteIndex
    let := (K'.subgroupOf H).fintypeQuotientOfFiniteIndex
    have key : T.restrict hH (ρ.relativeTrace K H u) = ρ.relativeTrace K' H ⟨T u, hu⟩ := by
      apply Subtype.ext
      simp only [LinearMap.coe_restrict_apply, relativeTrace, LinearMap.codRestrict_apply,
        LinearMap.sum_apply, map_sum]
      refine Fintype.sum_equiv e _ _ fun q => ?_
      induction q using Quotient.inductionOn' with
      | h a => exact hT _ a.2 u
    rw [key]
    exact Submodule.mem_iSup_of_mem K' (Submodule.mem_iSup_of_mem
      (by simpa only [lt_iff_le_not_ge, hle, hge] using hK) (LinearMap.mem_range_self _ _))
  (T.restrict hH).restrict fun _ hx => hinv hx

/-- The action of `N_G(H)` on the Brauer quotient `U(H)`: `g ∈ N_G(H)` acts through
`c_g : U^H → U^H`, `u ↦ g u`, which preserves `Σ_{K < H} tr^H_K(U^K)`.
See more: webb-finite-group-rep-theory, §12.5, unnumbered, p. 243.
Catalogue: rt-def-brauer-quotient. -/
def brauerQuotientRep (H : Subgroup G) [Finite H] :
    Representation R (Subgroup.normalizer (H : Set G)) (ρ.brauerQuotient H) :=
  have hH : ∀ g : Subgroup.normalizer (H : Set G), ∀ v ∈ invariants (ρ.comp H.subtype),
      ρ g v ∈ invariants (ρ.comp H.subtype) := fun g v hv => by
    refine (mem_invariants _ _).2 fun h => ?_
    have hh := (Subgroup.mem_set_normalizer_iff''.1 g.2 h).1 h.2
    have hv' : ρ ((g : G)⁻¹ * h * g) v = v := (mem_invariants _ _).1 hv ⟨_, hh⟩
    change ρ h (ρ g v) = ρ g v
    conv_rhs => rw [← hv', ← Module.End.mul_apply, ← map_mul]
    rw [← Module.End.mul_apply, ← map_mul, show (g : G) * ((g : G)⁻¹ * h * g) = h * g by group]
  { toFun := fun g => Submodule.mapQ _ _ ((ρ g).restrict (hH g))
      (fun x hx => (Aux.brauerKernelRestrict ρ H g.2 (ρ g) (fun h _ v => by
        rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
          inv_mul_cancel_right]) (hH g) ⟨x, hx⟩).2)
    map_one' := Submodule.linearMap_qext _ <| LinearMap.ext fun u => by
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      exact congrArg _ (Subtype.ext (by
        rw [LinearMap.coe_restrict_apply, OneMemClass.coe_one, map_one, Module.End.one_apply]))
    map_mul' := fun g₁ g₂ => Submodule.linearMap_qext _ <| LinearMap.ext fun u => by
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      exact congrArg _ (Subtype.ext (by
        rw [LinearMap.coe_restrict_apply, LinearMap.coe_restrict_apply,
          LinearMap.coe_restrict_apply, Subgroup.coe_mul, map_mul, Module.End.mul_apply])) }

end Representation

namespace MonoidHom

variable {R G A : Type*} [CommRing R] [Group G] [Ring A] [Algebra R A]
  (α : G →* (A ≃ₐ[R] A))

/-- The fixed-point subalgebra `A^H = {a | ∀ h ∈ H, ʰa = a}` of a G-algebra `α` at a subgroup
`H`. As a set it is `U^H` for the underlying representation `(AlgEquiv.toLinearMapHom R A).comp α`.
See more: webb-finite-group-rep-theory, §12.5, unnumbered, p. 243.
Catalogue: rt-def-brauer-quotient. -/
def fixedSubalgebra (H : Subgroup G) : Subalgebra R A where
  carrier := Representation.invariants (((AlgEquiv.toLinearMapHom R A).comp α).comp H.subtype)
  mul_mem' {a b} ha hb h := show α h (a * b) = a * b by
    rw [map_mul, show α h a = a from ha h, show α h b = b from hb h]
  one_mem' h := map_one (α h)
  add_mem' := (Representation.invariants _).add_mem
  zero_mem' := (Representation.invariants _).zero_mem
  algebraMap_mem' r h := (α h).commutes r

/-- The Brauer ideal of a G-algebra `α` at a finite subgroup `H`: `Σ_{K < H} tr^H_K(A^K)`, the
Brauer kernel of the underlying representation, as a two-sided ideal of `A^H` (it is closed under
left and right multiplication by `A^H`).
See more: webb-finite-group-rep-theory, §12.5, unnumbered, p. 243.
Catalogue: rt-def-brauer-quotient. -/
def brauerIdeal (H : Subgroup G) [Finite H] : TwoSidedIdeal (α.fixedSubalgebra H) :=
  TwoSidedIdeal.mk' {x | (⟨x, x.2⟩ : Representation.invariants
      (((AlgEquiv.toLinearMapHom R A).comp α).comp H.subtype)) ∈
      Representation.brauerKernel ((AlgEquiv.toLinearMapHom R A).comp α) H}
    (Submodule.zero_mem (Representation.brauerKernel ((AlgEquiv.toLinearMapHom R A).comp α) H))
    (fun hx hy => Submodule.add_mem
      (Representation.brauerKernel ((AlgEquiv.toLinearMapHom R A).comp α) H) hx hy)
    (fun hx => Submodule.neg_mem
      (Representation.brauerKernel ((AlgEquiv.toLinearMapHom R A).comp α) H) hx)
    (fun {c _} hy => (Representation.Aux.brauerKernelRestrict
      ((AlgEquiv.toLinearMapHom R A).comp α) H (Subgroup.one_mem _)
      (LinearMap.mulLeft R (c : A))
      (fun h hh v => show (c : A) * α h v = α (1 * h * 1⁻¹) ((c : A) * v) by
        rw [one_mul, inv_one, mul_one, map_mul, show α h c = c from c.2 ⟨h, hh⟩])
      (fun v hv h => show α h ((c : A) * v) = c * v by
        rw [map_mul, show α h c = c from c.2 h, show α h v = v from hv h]) ⟨_, hy⟩).2)
    (fun {_ c} hx => (Representation.Aux.brauerKernelRestrict
      ((AlgEquiv.toLinearMapHom R A).comp α) H (Subgroup.one_mem _)
      (LinearMap.mulRight R (c : A))
      (fun h hh v => show α h v * c = α (1 * h * 1⁻¹) (v * c) by
        rw [one_mul, inv_one, mul_one, map_mul, show α h c = c from c.2 ⟨h, hh⟩])
      (fun v hv h => show α h (v * c) = v * c by
        rw [map_mul, show α h c = c from c.2 h, show α h v = v from hv h]) ⟨_, hx⟩).2)

/-- The Brauer quotient `A(H) = A^H / Σ_{K < H} tr^H_K(A^K)` of a G-algebra `α` at a finite
subgroup `H`, an `R`-algebra.
See more: webb-finite-group-rep-theory, §12.5, unnumbered, p. 243.
Catalogue: rt-def-brauer-quotient. -/
abbrev brauerQuotient (H : Subgroup G) [Finite H] : Type _ :=
  α.fixedSubalgebra H ⧸ (α.brauerIdeal H).asIdeal

/-- The `N_G(H)`-algebra structure of the Brauer quotient `A(H)` of a G-algebra: `g ∈ N_G(H)`
acts by the `R`-algebra automorphism induced by `a ↦ ᵍa` on `A^H`, which preserves
`Σ_{K < H} tr^H_K(A^K)`.
See more: webb-finite-group-rep-theory, §12.5, unnumbered, p. 243.
Catalogue: rt-def-brauer-quotient. -/
def brauerQuotientAlgAut (H : Subgroup G) [Finite H] :
    Subgroup.normalizer (H : Set G) →* (α.brauerQuotient H ≃ₐ[R] α.brauerQuotient H) :=
  have hH : ∀ g : Subgroup.normalizer (H : Set G), ∀ a ∈ α.fixedSubalgebra H,
      α g a ∈ α.fixedSubalgebra H := fun g a ha h => by
    have hh := (Subgroup.mem_set_normalizer_iff''.1 g.2 h).1 h.2
    change α h (α g a) = α g a
    conv_rhs => rw [← show α ((g : G)⁻¹ * h * g) a = a from ha ⟨_, hh⟩]
    rw [← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, ← map_mul, ← map_mul,
      show (g : G) * ((g : G)⁻¹ * h * g) = h * g by group]
  have hmem (x : α.fixedSubalgebra H) : x ∈ (α.brauerIdeal H).asIdeal ↔
      (⟨x, x.2⟩ : Representation.invariants
        (((AlgEquiv.toLinearMapHom R A).comp α).comp H.subtype)) ∈
        Representation.brauerKernel ((AlgEquiv.toLinearMapHom R A).comp α) H :=
    TwoSidedIdeal.mem_asIdeal.trans (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x)
  let c (g : Subgroup.normalizer (H : Set G)) : α.fixedSubalgebra H →ₐ[R] α.fixedSubalgebra H :=
    ((α g : A →ₐ[R] A).comp (α.fixedSubalgebra H).val).codRestrict _ fun a => hH g a a.2
  let q (g : Subgroup.normalizer (H : Set G)) : α.brauerQuotient H →ₐ[R] α.brauerQuotient H :=
    Ideal.quotientMapₐ _ (c g) fun x hx => (hmem _).2 <|
      (Representation.Aux.brauerKernelRestrict
        ((AlgEquiv.toLinearMapHom R A).comp α) H g.2 (α g).toLinearMap
        (fun h _ v => show α g (α h v) = α (g * h * (g : G)⁻¹) (α g v) by
          rw [← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, ← map_mul, ← map_mul,
            inv_mul_cancel_right])
        (hH g) ⟨_, (hmem x).1 hx⟩).2
  (AlgEquiv.algHomUnitsEquiv R _).toMonoidHom.comp <| MonoidHom.toHomUnits
    { toFun := q
      map_one' := Ideal.Quotient.algHom_ext R <| AlgHom.ext fun a =>
        congrArg (Ideal.Quotient.mk _) (Subtype.ext (show α (1 : G) a = a by
          rw [map_one, AlgEquiv.one_apply]))
      map_mul' := fun g₁ g₂ => Ideal.Quotient.algHom_ext R <| AlgHom.ext fun a =>
        congrArg (Ideal.Quotient.mk _) (Subtype.ext (show α ((g₁ : G) * g₂) a = α g₁ (α g₂ a) by
          rw [map_mul, AlgEquiv.mul_apply])) }

/-- The Brauer morphism `Br^G_H : A^G → A(H)` of a G-algebra, an `R`-algebra hom: the inclusion
`A^G ⊆ A^H` followed by the quotient map. On the underlying representation it is
`Representation.brauerMorphism`.
See more: webb-finite-group-rep-theory, §12.5, unnumbered, p. 243.
Catalogue: rt-def-brauer-morphism. -/
def brauerMorphism (H : Subgroup G) [Finite H] :
    α.fixedSubalgebra ⊤ →ₐ[R] α.brauerQuotient H :=
  (Ideal.Quotient.mkₐ R (α.brauerIdeal H).asIdeal).comp
    (Subalgebra.inclusion (show α.fixedSubalgebra ⊤ ≤ α.fixedSubalgebra H from
      fun _ ha h => ha ⟨h, Subgroup.mem_top _⟩))

end MonoidHom
