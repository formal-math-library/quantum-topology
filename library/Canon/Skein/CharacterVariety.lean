import Canon.AlgebraicGeometry.Variety.AffineAlgebraicSet
import Canon.Skein.RingTheory
import Canon.Skein.SkeinModule
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Spectrum.Maximal.Defs
import Mathlib.Analysis.Complex.Circle

namespace Canon.Skein

open Matrix MvPolynomial Set
open scoped MatrixGroups

section Algebraic

variable {k : Type*} [Field k] {ι : Type*}

/-- [Bullock §2, p. 3] A closed algebraic set in `k^ι`: the common zero locus of a set of
polynomials in `k[x_i : i ∈ ι]` (Bullock: `ι = Fin m`, `k = ℂ`). This is another name for
`MvPolynomial.IsAffineAlgebraicSet`.
See more: Bullock, §2, unnumbered, prose (p. 3).
See more: Frohman–Gelca–Lofaro, §2.1, unnumbered (p. 3).
Catalogue: qt-def-coordinate-ring--skein-flat. -/
abbrev IsClosedAlgebraicSet (X : Set (ι → k)) : Prop :=
  MvPolynomial.IsAffineAlgebraicSet k X

/-- [Bullock §2, p. 3] The coordinate ring of `X ⊆ k^ι`: `k[x_i]` modulo the ideal of
polynomials vanishing on `X`. (For non-closed `X` this is the coordinate ring of its closure.)
Another name for `MvPolynomial.CoordinateRing`.
See more: bullock-characters, §2, unnumbered, prose (p. 3).
See more: frohman-gelca-lofaro-a-polynomial, §2.1, unnumbered (p. 3).
Catalogue: qt-def-coordinate-ring--skein-flat. -/
abbrev coordinateRing (X : Set (ι → k)) : Type _ :=
  MvPolynomial.CoordinateRing k X

end Algebraic

section Representations

variable (G : Type*) [Group G]

/-- [Bullock §2, p. 3] A representation of `G` in `SL₂(ℂ)`: a group homomorphism
`ρ : G → SL₂(ℂ)`.
See more: bullock-characters, §2, unnumbered, prose (p. 3).
Catalogue: qt-def-group-representation-into-sl2-c--skein-flat. -/
abbrev SL2Representation : Type _ := G →* SL(2, ℂ)

variable {G}

/-- [Przytycki–Sikora §7, Corollary 7.2; Bullock §2] The character `χ_ρ = tr ∘ ρ : G → ℂ`
(no sign).
See more: bullock-characters, §2, unnumbered, prose (p. 3).
Catalogue: qt-def-trace-function--skein-flat. -/
def character (ρ : SL2Representation G) : G → ℂ :=
  fun g => trace (ρ g : Matrix (Fin 2) (Fin 2) ℂ)

/-- [Przytycki–Sikora §7, Corollary 7.2] `χ : G → ℂ` is an `SL₂(ℂ)`-character of `G`: it is the
trace `χ = tr ∘ ρ` of some representation `ρ : G → SL₂(ℂ)`.
See more: przytycki-sikora, p. 30, prose, unnumbered (p. 30).
See more: bullock-characters, §2, unnumbered, prose (p. 3).
Catalogue: qt-def-character-variety-underlying-set--skein-flat. -/
def IsSL2Character (χ : G → ℂ) : Prop :=
  ∃ ρ : SL2Representation G, character ρ = χ

variable (G)

/-- [Przytycki–Sikora §7, p. 30; Bullock §2] The set `X(G)` of all `SL₂(ℂ)`-characters of `G`.
See more: przytycki-sikora, p. 30, prose, unnumbered (p. 30).
See more: bullock-characters, §2, unnumbered, prose (p. 3).
Catalogue: qt-def-character-variety-underlying-set--skein-flat. -/
def sl2Characters : Set (G → ℂ) := {χ | IsSL2Character χ}

/-- [Bullock §2; our convention] `Hom(G, SL₂(ℂ))` as a subset of `ℂ^{G × 2 × 2}`, a
representation recorded by the entries `ρ(g)ᵢⱼ` of all its matrices.
See more: bullock-frohman-kania-bartoszynska-understanding, §2, unnumbered (p. 4).
See more: bullock-characters, §2, unnumbered, prose (p. 3).
Catalogue: qt-def-sl2-c-representation-variety--skein-flat. -/
def representationVariety : Set (G × Fin 2 × Fin 2 → ℂ) :=
  range fun (ρ : SL2Representation G) p => (ρ p.1 : Matrix (Fin 2) (Fin 2) ℂ) p.2.1 p.2.2

/-- [Track convention] Evaluation of polynomials in the matrix-entry coordinates `x_{g,i,j}`
on `Hom(G, SL₂(ℂ))`.
See more: bullock-frohman-kania-bartoszynska-understanding, §2, unnumbered (p. 4).
Catalogue: qt-def-sl2-c-representation-variety--skein-flat. -/
noncomputable def entryCoordinates :
    MvPolynomial (G × Fin 2 × Fin 2) ℂ →ₐ[ℂ] (SL2Representation G → ℂ) :=
  aeval fun p ρ => (ρ p.1 : Matrix (Fin 2) (Fin 2) ℂ) p.2.1 p.2.2

/-- [Track convention] The coordinate ring `ℂ[Hom(G, SL₂)]`: the polynomial functions in the
matrix entries, as a subalgebra of all functions on `Hom(G, SL₂(ℂ))`; BFKB's reduced `R[M]`
(not the unreduced universal algebra of Brumfiel–Hilden).
See more: bullock-frohman-kania-bartoszynska-understanding, §2, unnumbered (p. 4).
Catalogue: qt-def-sl2-c-representation-variety--skein-flat. -/
noncomputable def representationCoordinateRing : Subalgebra ℂ (SL2Representation G → ℂ) :=
  (entryCoordinates G).range

variable {G}

/-- [Track convention; BFKB §2] The conjugate representation `g ↦ A ρ(g) A⁻¹`.
See more: bullock-frohman-kania-bartoszynska-understanding, §2, unnumbered (p. 4).
Catalogue: qt-def-conjugation-action-on-r-m--skein-flat. -/
def conjugateRepresentation (A : SL(2, ℂ)) (ρ : SL2Representation G) : SL2Representation G :=
  (MulAut.conj A).toMonoidHom.comp ρ

variable (G)

/-- [Track convention; BFKB §2] The functions on `Hom(G, SL₂(ℂ))` invariant under conjugation by
every `A ∈ SL₂(ℂ)`, i.e. fixed by `f ↦ f ∘ conj_A`; on `ℂ[Hom(G, SL₂)]` these are exactly the
fixed points of `conjugationAction`.
See more: bullock-frohman-kania-bartoszynska-understanding, §2, unnumbered (p. 4).
Catalogue: qt-def-conjugation-action-on-r-m--skein-flat. -/
noncomputable def conjugationInvariants : Subalgebra ℂ (SL2Representation G → ℂ) :=
  ⨅ A : SL(2, ℂ), AlgHom.equalizer
    (AlgHom.pi fun ρ => Pi.evalAlgHom ℂ (fun _ => ℂ) (conjugateRepresentation A ρ))
    (AlgHom.id ℂ _)

/-- [BFKB §2] The action of `SL₂(ℂ)` on `ℂ[Hom(G, SL₂)]` by algebra automorphisms,
`(A · f)(ρ) = f(A⁻¹ ρ A)`, i.e. `A · f = f ∘ conj_{A⁻¹}`: a left action, and `f` is fixed by
every `A` exactly when `f ∈ conjugationInvariants G`.
See more: bullock-frohman-kania-bartoszynska-understanding, §2, unnumbered (p. 4).
Catalogue: qt-def-conjugation-action-on-r-m--skein-flat. -/
noncomputable def conjugationAction :
    SL(2, ℂ) →* (representationCoordinateRing G ≃ₐ[ℂ] representationCoordinateRing G) :=
  have key : ∀ (B : SL(2, ℂ)) (f : representationCoordinateRing G),
      (fun ρ => f.1 (conjugateRepresentation B ρ)) ∈ representationCoordinateRing G := by
    rintro B ⟨f, P, rfl⟩
    have h := AlgHom.congr_fun (show ((entryCoordinates G).comp (aeval fun p : G × Fin 2 × Fin 2 =>
        ∑ k : Fin 2, ∑ l : Fin 2, C ((B : Matrix (Fin 2) (Fin 2) ℂ) p.2.1 k *
          ((B⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) l p.2.2) * X (p.1, k, l))) =
        (AlgHom.pi fun ρ => Pi.evalAlgHom ℂ (fun _ => ℂ) (conjugateRepresentation B ρ)).comp
          (entryCoordinates G) from algHom_ext fun p => funext fun ρ => by
      simp only [AlgHom.comp_apply, aeval_X, map_sum, map_mul, entryCoordinates, algHom_C,
        AlgHom.pi_apply, Pi.evalAlgHom_apply, conjugateRepresentation, MonoidHom.coe_comp,
        MulEquiv.coe_toMonoidHom, Function.comp_apply, MulAut.conj_apply,
        SpecialLinearGroup.coe_mul, mul_apply, Finset.sum_apply, Pi.mul_apply]
      simp only [Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring) P
    exact ⟨_, h⟩
  let act (B : SL(2, ℂ)) : representationCoordinateRing G →ₐ[ℂ] representationCoordinateRing G :=
    ((AlgHom.pi fun ρ => Pi.evalAlgHom ℂ (fun _ => ℂ) (conjugateRepresentation B ρ)).comp
      (representationCoordinateRing G).val).codRestrict _ (key B)
  { toFun := fun A => AlgEquiv.ofAlgHom (act A⁻¹) (act A)
      (AlgHom.ext fun f => Subtype.ext <| funext fun ρ => congrArg f.1 <| MonoidHom.ext fun g => by
        simp only [conjugateRepresentation, MulEquiv.toMonoidHom_eq_coe, map_inv,
          MonoidHom.coe_comp, MonoidHom.coe_coe, MulAut.coe_inv, Function.comp_apply,
          MulAut.conj_symm_apply, mul_assoc, MulAut.conj_apply, mul_inv_cancel_left,
          mul_inv_cancel, mul_one])
      (AlgHom.ext fun f => Subtype.ext <| funext fun ρ => congrArg f.1 <| MonoidHom.ext fun g => by
        simp only [conjugateRepresentation, map_inv, MulEquiv.toMonoidHom_eq_coe,
          MonoidHom.coe_comp, MonoidHom.coe_coe, MulAut.coe_inv, Function.comp_apply,
          MulAut.conj_apply, mul_assoc, MulAut.conj_symm_apply, inv_mul_cancel_left,
          inv_mul_cancel, mul_one])
    map_one' := AlgEquiv.ext fun f => Subtype.ext <| funext fun ρ => congrArg f.1 <|
      MonoidHom.ext fun g => by
        simp only [conjugateRepresentation, inv_one, map_one, MulEquiv.toMonoidHom_eq_coe,
          MonoidHom.coe_comp, MonoidHom.coe_coe, MulAut.coe_one, Function.comp_apply, id_eq]
    map_mul' := fun A B => AlgEquiv.ext fun f => Subtype.ext <| funext fun ρ => congrArg f.1 <|
      MonoidHom.ext fun g => by
        simp only [conjugateRepresentation, _root_.mul_inv_rev, map_mul, map_inv,
          MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp, MonoidHom.coe_coe, MulAut.coe_mul,
          MulAut.coe_inv, Function.comp_apply, MulAut.conj_symm_apply, mul_assoc] }

/-- [Track convention] The invariant ring `ℂ[Hom(G, SL₂)]^{SL₂}`, the coordinate ring of `X(G)`.
See more: bullock-frohman-kania-bartoszynska-understanding, §2, unnumbered (p. 4).
See more: detcherry-kalfagianni-sikora-small-manifolds, p. 2, prose (p. 2).
Catalogue: qt-def-character-variety-underlying-set--skein-flat. -/
noncomputable def invariantCoordinateRing : Subalgebra ℂ (SL2Representation G → ℂ) :=
  representationCoordinateRing G ⊓ conjugationInvariants G

/-- [Przytycki–Sikora §7, p. 30; track convention] The `SL₂(ℂ)`-character variety
`X(G) = MaxSpec ℂ[Hom(G, SL₂)]^{SL₂}`, defined for every group `G`. Without finite generation it is not claimed.
See more: detcherry-kalfagianni-sikora-small-manifolds, p. 2, prose (p. 2).
See more: bullock-characters, §2, unnumbered, prose (p. 3).
See more: bullock-frohman-kania-bartoszynska-understanding, §2, unnumbered (p. 4).
Catalogue: qt-def-character-variety-underlying-set--skein-flat. -/
abbrev characterVariety : Type _ := MaximalSpectrum (invariantCoordinateRing G)

variable {G}

/-- [Przytycki–Sikora §7, p. 30; Bullock §2, p. 3] The point `[ρ]` of `X(G)` of a representation
`ρ : G → SL₂(ℂ)`: the kernel of evaluation at `ρ` on `ℂ[Hom(G, SL₂)]^{SL₂}`, a maximal ideal
because evaluation is onto `ℂ` (the constants). So `f ∈ [ρ]` iff `f(ρ) = 0`.
See more: przytycki-sikora, p. 30, prose, unnumbered (p. 30).
See more: bullock-characters, §2, unnumbered, prose (p. 3).
See more: detcherry-kalfagianni-sikora-small-manifolds, p. 2, prose (p. 2).
Catalogue: qt-def-character-variety-underlying-set--skein-flat. -/
noncomputable def SL2Representation.toCharacterVariety (ρ : SL2Representation G) :
    characterVariety G :=
  ⟨RingHom.ker ((Pi.evalAlgHom ℂ (fun _ => ℂ) ρ).comp (invariantCoordinateRing G).val),
    RingHom.ker_isMaximal_of_surjective _ fun c => ⟨algebraMap ℂ _ c, AlgHom.commutes _ c⟩⟩

/-- [Bullock §2, p. 3; Przytycki–Sikora §7, p. 30 (`τ_g`)] The trace function
`t_γ : ρ ↦ tr ρ(γ)`, a regular function on `X(G)`.
See more: bullock-characters, §2, unnumbered, prose (p. 3).
See more: przytycki-sikora, p. 30, prose, unnumbered (p. 30).
See more: detcherry-kalfagianni-sikora-small-manifolds, §3, unnumbered (p. 14).
Catalogue: qt-def-trace-function--skein-flat. -/
noncomputable def traceFunction (γ : G) : invariantCoordinateRing G :=
  ⟨fun ρ => character ρ γ,
    ⟨X (γ, 0, 0) + X (γ, 1, 1), by
      funext ρ
      simp only [entryCoordinates, AlgHom.toRingHom_eq_coe, Fin.isValue, RingHom.coe_coe,
        map_add, aeval_X, Pi.add_apply, character, trace, diag_apply, Fin.sum_univ_two]⟩,
    Algebra.mem_iInf.2 fun A => by
      funext ρ
      change trace ((A * ρ γ * A⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = _
      rw [mul_assoc, SpecialLinearGroup.coe_mul, trace_mul_comm, ← SpecialLinearGroup.coe_mul,
        inv_mul_cancel_right]
      rfl⟩

variable (G)

/-- [Bullock §2, p. 3] The ring of characters `R(G)`: the coordinate ring of the set `X(G)` of
characters, i.e. the functions on it that are polynomials in the trace functions
`χ ↦ χ(γ)`. Bullock's `R(M)` is `ringOfCharacters (FundamentalGroup M x)`.
See more: bullock-characters, §2, unnumbered, prose (p. 3).
Catalogue: qt-def-ring-of-characters--skein-flat. -/
noncomputable def ringOfCharacters : Subalgebra ℂ (sl2Characters G → ℂ) :=
  Algebra.adjoin ℂ (range fun (γ : G) (χ : sl2Characters G) => χ.1 γ)

end Representations

section Knots

open unitInterval

variable {M : Type*} [TopologicalSpace M] {bdry : Set M} {x : M}

/-- [Bullock §2, p. 3] `γ ∈ π₁(M, x)` is freely homotopic to the knot `K`, with one of its two
orientations: `K` has one component, and some loop `p` representing `γ` is homotopic through
closed loops (`H (u, 0) = H (u, 1)`) to the core `t ↦ K(e^{± 2π i t}, ½)` of `K`.
See more: bullock-characters, §2, unnumbered, prose (p. 3).
See more: detcherry-kalfagianni-sikora-small-manifolds, §3, unnumbered (p. 14).
Catalogue: qt-def-trace-function--skein-flat. -/
def IsFreelyHomotopicToKnot (K : FramedLink M bdry) (γ : FundamentalGroup M x) : Prop :=
  K.n = 1 ∧ ∃ (p : Path x x) (H : C(I × I, M)) (s : ℝ), (s = 1 ∨ s = -1) ∧
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = γ ∧ (∀ t, H (0, t) = p t) ∧
    (∀ u, H (u, 0) = H (u, 1)) ∧ ∀ (i : Fin K.n) (c t : I), (c : ℝ) = 1 / 2 →
      H (1, t) = K.toFun (i, Circle.exp (s * (2 * Real.pi * t)), c)

/-- [Bullock §2, p. 3] The trace functions determined by a knot `K`: the `t_γ` for `γ ∈ π₁(M, x)`
freely homotopic to `K` with either orientation (a single function when `x` and `K` lie in the
same path component).
See more: bullock-characters, §2, unnumbered, prose (p. 3).
See more: detcherry-kalfagianni-sikora-small-manifolds, §3, unnumbered (p. 14).
Catalogue: qt-def-trace-function--skein-flat. -/
noncomputable def knotTraceFunctions (K : FramedLink M bdry) :
    Set (invariantCoordinateRing (FundamentalGroup M x)) :=
  traceFunction '' {γ | IsFreelyHomotopicToKnot K γ}

end Knots

end Canon.Skein
