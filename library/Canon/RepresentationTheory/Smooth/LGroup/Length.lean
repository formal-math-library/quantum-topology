import Canon.RepresentationTheory.Smooth.LGroup.Basic
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.RingTheory.Length

open CategoryTheory

namespace Representation

section Length

variable {k G V : Type*} [CommRing k] [Monoid G] [AddCommGroup V] [Module k V]

/-- The length `l(π)` of a representation: the length of a composition (Jordan–Hölder) series of
subrepresentations, i.e. the length of `π` as a module over the group algebra `k[G]`; `⊤` when
there is no finite one, `0` for the zero representation.
See more: bernstein-zelevinsky-induced, 1.2.
Catalogue: nt-def-length-of-a-module. -/
noncomputable def length (ρ : Representation k G V) : ℕ∞ :=
  Module.length (MonoidAlgebra k G) ρ.asModule

end Length

section Pairing

variable {k G V₁ V₂ : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V₁] [Module k V₁]
  [AddCommMonoid V₂] [Module k V₂]

/-- The space of `χ`-pairings of `π₁` and `π₂`: the bilinear forms `B` on `E₁ × E₂` with
`χ(g) · B(π₁(g)e₁, π₂(g)e₂) = B(e₁, e₂)` for all `g`, `e₁`, `e₂`. A pairing is non-degenerate with
respect to `π₁` (resp. `π₂`) when it is `LinearMap.SeparatingLeft` (resp. `SeparatingRight`).
See more: bernstein-zelevinsky-induced, Definition, §3.6.
Catalogue: nt-def-pairing-of-two-representations. -/
def pairings (χ : G →* kˣ) (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂) :
    Submodule k (V₁ →ₗ[k] V₂ →ₗ[k] k) where
  carrier := {B | ∀ g e₁ e₂, (χ g : k) * B (ρ₁ g e₁) (ρ₂ g e₂) = B e₁ e₂}
  zero_mem' _ _ _ := by simp only [LinearMap.zero_apply, mul_zero]
  add_mem' ha hb g e₁ e₂ := by
    simp only [LinearMap.add_apply, mul_add, ha g e₁ e₂, hb g e₁ e₂]
  smul_mem' c B hB g e₁ e₂ := by
    simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [mul_left_comm, hB g e₁ e₂]

end Pairing

/-- `Bil(π₁, π₂)`: the space of `Δ_G`-pairings, `Δ_G = mod_G⁻¹` the module of `G`, i.e. of the
bilinear forms with `B(π₁(g)e₁, π₂(g)e₂) = mod_G(g) B(e₁, e₂)`, `mod_G` Mathlib's
`Measure.modularCharacter`.
See more: bernstein-zelevinsky-induced, §3.6.
Catalogue: nt-not-bil-space-of-pairings. -/
noncomputable def bil {G V₁ V₂ : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [AddCommMonoid V₁] [Module ℂ V₁] [AddCommMonoid V₂] [Module ℂ V₂]
    (ρ₁ : Representation ℂ G V₁) (ρ₂ : Representation ℂ G V₂) :
    Submodule ℂ (V₁ →ₗ[ℂ] V₂ →ₗ[ℂ] ℂ) :=
  pairings ((Units.map (Complex.ofRealHom.comp NNReal.toRealHom).toMonoidHom).comp
    (MeasureTheory.Measure.modularCharacter (G := G)).toHomUnits)⁻¹ ρ₁ ρ₂

end Representation

namespace SmoothRep

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The subquotient `π₂/π₁` of `π ∈ Alg G` cut out by subrepresentations `π₁ = W₁`, `π₂ = W₂`:
the representation of `G` on `W₂ / (W₁ ∩ W₂)` (which is `W₂/W₁` when `W₁ ≤ W₂`).
See more: bernstein-zelevinsky-induced, 1.2.
Catalogue: nt-def-subquotient. -/
def subquotient (X : SmoothRep G) (W₁ W₂ : Subrepresentation X.obj.ρ) : SmoothRep G :=
  ⟨Rep.of (W₂.toRepresentation.quotient (W₁.toSubmodule.comap W₂.toSubmodule.subtype)
      fun g x hx => W₁.apply_mem_toSubmodule (v := (x : X.obj.V)) g hx),
    fun v => by
      obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ v
      obtain ⟨K, hK, hw⟩ := X.property (w : X.obj.V)
      exact ⟨K, hK, fun k hk => (congrArg (W₁.toSubmodule.comap W₂.toSubmodule.subtype).mkQ
        (Subtype.ext (hw k hk) : W₂.toRepresentation k w = w) :)⟩⟩

/-- `JH(π)`: the subset of `Irr G` consisting of the isomorphism classes of irreducible
representations isomorphic to a subquotient `W₂ / W₁` of `π`.
See more: bernstein-zelevinsky-induced, 1.2.
Catalogue: nt-def-jordan-h-lder-constituents. -/
def jordanHolderSet (X : SmoothRep G) : Set (IrrClasses G) :=
  {ω | ∃ Y : Irr G, Quotient.mk (isIsomorphicSetoid (Irr G)) Y = ω ∧
    ∃ W₁ W₂ : Subrepresentation X.obj.ρ, W₁ ≤ W₂ ∧ Nonempty (Y.obj ≅ X.subquotient W₁ W₂)}

open scoped Classical in
/-- `JH⁰(π)` for `l(π) < ∞`: the multiset of the irreducible quotients `s(i+1)/s(i)` of a
Jordan–Hölder series `s` of `π`, each `ω ∈ JH(π)` counted with its multiplicity in `s`.
See more: bernstein-zelevinsky-induced, 1.2.
Catalogue: nt-def-jordan-h-lder-multiset-with-multiplicities. -/
noncomputable def jordanHolderMultiset (X : SmoothRep G) (_h : X.obj.ρ.length ≠ ⊤) :
    Multiset (IrrClasses G) :=
  if hfin : IsFiniteLength (MonoidAlgebra ℂ G) X.obj.ρ.asModule then
    let s := (isFiniteLength_iff_exists_compositionSeries.1 hfin).choose
    Finsupp.toMultiset <| Finsupp.ofSupportFinite
      (fun ω => Nat.card {i : Fin s.length // ∃ Y : Irr G,
        Quotient.mk (isIsomorphicSetoid (Irr G)) Y = ω ∧ Nonempty (Y.obj ≅ X.subquotient
          (.ofSubmodule' (s i.castSucc)) (.ofSubmodule' (s i.succ)))})
      (by
        have fin : ∀ {ι : Type} [Finite ι] (P : ι → IrrClasses G → Prop),
            (∀ i ω ω', P i ω → P i ω' → ω = ω') →
              (Function.support fun ω => Nat.card {i // P i ω}).Finite := by
          intro ι _ P hP
          refine (Set.finite_iUnion fun i => Set.Subsingleton.finite (s := {ω | P i ω})
            fun ω h ω' h' => hP i ω ω' h h').subset fun ω hω => ?_
          by_contra hne
          exact Function.mem_support.1 hω
            (Nat.card_eq_zero.2 (Or.inl ⟨fun ⟨i, hi⟩ => hne (Set.mem_iUnion.2 ⟨i, hi⟩)⟩))
        refine fin _ ?_
        rintro i ω ω' ⟨Y, rfl, ⟨e⟩⟩ ⟨Y', rfl, ⟨e'⟩⟩
        exact Quotient.sound (Nonempty.intro (ObjectProperty.isoMk _ (e ≪≫ e'.symm))))
  else 0

end SmoothRep
