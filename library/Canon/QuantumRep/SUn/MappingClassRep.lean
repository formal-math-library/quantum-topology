/-
The quantum SU(n) representations of the mapping class group and their asymptotic faithfulness.
-/
import Canon.Lemmas.SharedLemmasB.ForgottenPoint
import Canon.Lemmas.StableMappingClass.Forget.Surjective
import Canon.Lemmas.Surface.PunctureLoop
import Canon.Manifold.Orientation.Euclidean
import Canon.QuantumRep.SUn.Representation

/-!
# The quantum `SU(n)` representations of mapping classes

A diffeomorphism of a closed oriented surface that fixes the puncture acts on the moduli space of
flat connections, and a lift to the line bundle lets it act by bundle maps on the Verlinde bundle,
hence on the flat sections of its projectivisation.  These are lines in a finite dimensional
vector space, and the diffeomorphism acts on them by a linear automorphism up to scalars.

For trivial holonomy round the puncture this is an action of the mapping class group of the closed
surface; for other holonomies it is one of the mapping classes that fix the puncture.

## Main definitions

* `QuantumRep.SUn.QuantumModuli.FlatProjectiveSection`: covariantly constant sections of the
  projectivised Verlinde bundle.
* `QuantumRep.SUn.QuantumModuli.IsQuantumRepresentation`: the projective representation of level
  `k`.
* `QuantumRep.SUn.QuantumModuli.IsAsymptoticallyFaithful`: only the identity of the mapping class
  group of the closed surface is trivial at all levels.
-/

open FlatConnection
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace AdditionalLemmas

/-- The puncture `p` is one of the marked points `P`, unless `d = 0`.  Then the mapping classes of
the surface with these marked points act on the moduli space.  A push of `p`, which is trivial once
`p` is forgotten, multiplies the holonomies by powers of `exp(2πid/n)`. -/
def MarksPuncture {S : Type*} {n : ℕ} (p : S) (P : Set S) (d : ZMod n) : Prop :=
  d ≠ 0 → p ∈ P

instance {S : Type*} {n : ℕ} (p : S) (d : ZMod n) : Fact (MarksPuncture p {p} d) :=
  ⟨fun _ => rfl⟩

instance {S : Type*} {n : ℕ} (p : S) (P : Set S) : Fact (MarksPuncture p P (0 : ZMod n)) :=
  ⟨fun h => absurd rfl h⟩

end AdditionalLemmas

namespace QuantumRep.SUn

/-- The bijection `f` of `X` is projectively linear for the evaluations `value` in the subspace
`F`: some linear automorphism `L` of `F` sends the value at `x` to a multiple of that at `f x`. -/
def IsProjectivelyLinear {X V : Type*} [AddCommGroup V] [Module ℂ V] (F : Submodule ℂ V)
    (value : X → V → Prop) (f : X → X) : Prop :=
  ∃ L : F ≃ₗ[ℂ] F, ∀ (x : X) (v : F) (w : V), value x v → value (f x) w →
    ∃ a : ℂ, w = a • (L v : V)

/-- The map `f` of the classes of `flat` families for `r` is the one that `move` induces: `move`
keeps a family flat, and `f` sends its class to that of the moved family. -/
def Descends {X : Type*} {flat : X → Prop} (r : Setoid {x // flat x}) (move : X → X)
    (f : Quotient r → Quotient r) : Prop :=
  ∀ x : {x // flat x}, ∃ h : flat (move x.1), f (Quotient.mk r x) = Quotient.mk r ⟨move x.1, h⟩

/-- For every element of `Γ₀` but `1` there is a `k` such that no element of `Γ` with this `image`
is in the kernel of `ρ k`. -/
def DetectsNontrivial {Γ Γ₀ : Type*} [Group Γ] [Group Γ₀] (image : Γ → Γ₀ → Prop)
    {G : ℕ+ → Type*} [∀ k, Group (G k)] (ρ : ∀ k, Γ →* G k) : Prop :=
  ∀ φ₀, φ₀ ≠ 1 → ∃ k, ∀ φ, image φ φ₀ → ρ k φ ≠ 1

/-- The marking `μ` of the extension read off `S ∖ p` preserves the orientation `o`: in coordinates
about `p` that preserve the orientation at their centre, the anticlockwise unit circle goes to
`J = [a₁, b₁] ⋯ [a_g, b_g]`.

See more: andersen-asymptotic-faithfulness p.5
See more: standard notion (an orientation-preserving marking of a punctured surface: standard generators whose product of commutators is the positive loop round the puncture; Farb and Margalit, A primer on mapping class groups, 8.1)
Convention: `aᵢ` meets `bᵢ` with sign `+1`, so the generator `1 ∈ ℤ` of the central extension is the positive loop round the puncture, where the holonomy is then `exp(2πid/n)`. -/
def MarkingPreservesOrientation {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {p : S}
    {q : ({p}ᶜ : Set S)} {g : ℕ} (o : Manifold.Orientation (𝓡 2) S)
    (μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g) : Prop :=
  ∃ (D : EuclideanSpace ℝ (Fin 2) → S) (c : C(Circle, ({p}ᶜ : Set S))) (δ : Path (c 1) q),
    Topology.IsOpenEmbedding D ∧ D 0 = p ∧
      (Manifold.Orientation.euclidean 2).PreservesAt o D 0 ∧
      (∀ z, (c z : S) = D (Surface.circlePlane z)) ∧
      μ (QuotientGroup.mk (Surface.PunctureMarking.loopClass c δ)) = SurfaceGroupExtension.centre g

end QuantumRep.SUn

namespace FurtherNotions.ClosedSurface

open SharedLemmasB.ForgottenPoint QuantumRep.SUn

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {g : ℕ} (Sg : Surface.ClosedOriented S g) {p : S}

/-- Every mapping class of the closed surface comes from one that fixes `p`. -/
theorem exists_forgetsTo (p : S) (φ₀ : Surface.Mod Sg.orientation (∅ : Set S)) :
    ∃ φ : Surface.Mod Sg.orientation ({p} : Set S), ForgetsTo φ φ₀ :=
  have := Sg.isOfType.isTopologicalManifold.t2Space
  have := Sg.isOfType.pathConnectedSpace
  (StableMappingClass.forgetMarked_singleton_surjective Sg.orientation p φ₀).imp fun φ h =>
    (forgetsTo_iff φ φ₀).2 h

end FurtherNotions.ClosedSurface

namespace QuantumRep.SUn.QuantumModuli

open AdditionalLemmas FurtherNotions.ClosedSurface

variable {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d) (k : ℕ+)
  (u : (SurfaceGroupExtension g →* SL(2, ℝ)) →
    (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
        ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ) →ₗ[ℂ]
        ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ))

/-- Two covariantly constant families give one section of the projectivised bundle when their
values at every point of Teichmüller space are proportional. -/
def proportional (hu : Q.IsHitchinOperator k u) :
    Setoid {S // Q.IsCovariantConstant k u hu S} where
  r S T := ∀ h, IsTeichmullerPoint h → ∃ a : ℂ, T.1 h = a • S.1 h
  iseqv :=
    { refl := fun _ _ _ => ⟨1, (one_smul _ _).symm⟩
      symm := fun {S T} e h hh => by
        obtain ⟨a, ha⟩ := e h hh
        have ha0 : a ≠ 0 := fun h0 => (T.2.1 h hh).2 (by rw [ha, h0, zero_smul])
        exact ⟨a⁻¹, by rw [ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]⟩
      trans := fun e e' h hh => by
        obtain ⟨a, ha⟩ := e h hh
        obtain ⟨b, hb⟩ := e' h hh
        exact ⟨b * a, by rw [hb, ha, smul_smul]⟩ }

/-- The covariantly constant sections of the projectivised Verlinde bundle of level `k` over
Teichmüller space: at every point the line of a non-zero holomorphic section, covariantly constant
along every path for Hitchin's connection of the projectivised bundle, whose operators are `u`.

See more: andersen-asymptotic-faithfulness p.1
See more: andersen-ueno-rt-from-cft p.4
Convention: a section is a family of non-zero representatives at all markings, two families being one section when they are proportional at every point of Teichmüller space. -/
abbrev FlatProjectiveSection (hu : Q.IsProjectiveHitchinConnection k u) : Type :=
  Quotient (Q.proportional k u hu.toIsHitchinOperator)

/-- The value at the point `h` of Teichmüller space of one of the families that give a section
of the projectivised bundle: the vectors that span the line of the section at `h`.

See more: standard notion (the value at a point of a section of a projective bundle: a line of the fibre)
Convention: evaluation at a point is recorded as the relation between a section and the non-zero vectors of its line there; at markings outside Teichmüller space it has no meaning, the values of every representative counting. -/
def IsValueAt (hu : Q.IsProjectiveHitchinConnection k u) (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (x : Q.FlatProjectiveSection k u hu)
    (v : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ) : Prop :=
  ∃ T, (Quotient.mk _ T : Q.FlatProjectiveSection k u hu) = x ∧ T.1 h = v

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] (Sg : Surface.ClosedOriented S g) {p : S} {q : ({p}ᶜ : Set S)}
  (μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g)

/-- `ρ` is the quantum `SU(n)` representation of level `k` of the mapping class group of the surface
with marked points `P`: for `P = ∅`, where `d = 0`, the group `Γ` of the closed surface, and for
`P = {p}` the classes fixing the puncture.  It is a homomorphism to the transformations of the
covariantly constant sections of the projectivised Verlinde bundle of Hitchin's connection, whose
operators are `u`.
* The connection is projectively flat: such a section passes through every non-zero vector.
* Every diffeomorphism fixing `p` induces an automorphism `α` of the extended fundamental group with
  a lift to the line bundle, and its class acts as the translation by `α` with any such lift.
* The marking `μ` of the extension preserves the orientation of the surface, so that the
  holonomy round the puncture is `d` and the points of Teichmüller space are complex structures
  of the oriented surface.
* It is a projective representation: at every point of Teichmüller space, where these sections
  are the lines of the fibre, each class acts by a linear automorphism up to a scalar.

The source speaks of `Γ` for every `d`.  For `d ≠ 0` a push of the puncture, which is trivial in
`Γ`, can move the moduli space and the flat sections.  So `Γ` acts on these only up to the pushes,
and the classes fixing the puncture are represented in its place.

See more: standard textbooks
See more: andersen-asymptotic-faithfulness p.1
Convention: `P = ∅`: `Γ`, if `d = 0`. Else pushes of `p` move `M` (by `n`-torsion): classes fixing `p`, not `Γ`, act on `M`, in `ρ_k`. `Q`: `M`, `(L,∇)`; `u`: Hitchin's operators mod scalar one-forms. Flat sections, lifts are clauses, so existence asserts them. `aᵢ·bᵢ = +1`. `n = 1` (`M` a point) allowed. -/
def IsQuantumRepresentation (_hg : 2 ≤ g) (_hn : 1 ≤ n)
    (_hμ : MarkingPreservesOrientation Sg.orientation μ) (hu : Q.IsProjectiveHitchinConnection k u)
    {P : Set S} [Fact (MarksPuncture p P d)]
    (ρ : Surface.Mod Sg.orientation P →* Equiv.Perm (Q.FlatProjectiveSection k u hu))
    (_hP : P ⊆ {p} := by first | exact Set.Subset.rfl | exact Set.empty_subset _) : Prop :=
  Q.HasFlatSections k u hu.toIsHitchinOperator ∧
    (∀ φ, ∃ α, Surface.Mod.InducesExtensionAut Sg μ φ α ∧
      Nonempty (Q.BundleLift fun m m' => m' = α • m)) ∧
    (∀ (f : Surface.diffeoGroup Sg.orientation ({p} : Set S))
        (hf : f.1 ∈ Surface.diffeoGroup Sg.orientation P) α,
      Surface.Mod.InducesExtensionAut Sg μ (QuotientGroup.mk f) α →
        ∀ Ψ : Q.BundleLift fun m m' => m' = α • m,
          Descends (Q.proportional k u hu.toIsHitchinOperator) (Q.translate α Ψ)
            (ρ (QuotientGroup.mk ⟨f.1, hf⟩))) ∧
    ∀ φ h hh, IsProjectivelyLinear (Q.verlindeFibre k h hh)
      (Q.IsValueAt k u hu h) (ρ φ)

omit k u in
/-- The quantum `SU(n)` representations `ρ k` of the mapping class group `Γ` of the closed surface,
`n` and `d` fixed and the level `k` running over the positive integers, are asymptotically faithful:
only the identity of `Γ` is trivial at every level, so that for every other class of `Γ` there is a
level `k` at which no diffeomorphism in it has the value `1`.

See more: standard textbooks
See more: andersen-asymptotic-faithfulness p.2
Convention: the action on `M` is one of `Γ` for `d = 0` only: `P = ∅`, the source's case, `ρ k` representing `Γ` itself. Otherwise pushes of `p` act by `n`-torsion; `ρ k` exists for the classes fixing `p` (`P = {p}`), and `φ ∈ Γ` is projectively trivial when a class over it is. For `d = 0` both agree. -/
def IsAsymptoticallyFaithful {hg : 2 ≤ g} {hn : 1 ≤ n}
    {hμ : MarkingPreservesOrientation Sg.orientation μ}
    {v : ℕ+ → (SurfaceGroupExtension g →* SL(2, ℝ)) →
      (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
        ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ) →ₗ[ℂ]
        ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ)}
    {hv : ∀ k, Q.IsProjectiveHitchinConnection k (v k)} {P : Set S} {hP : P ⊆ {p}}
    [Fact (MarksPuncture p P d)]
    {ρ : ∀ k, Surface.Mod Sg.orientation P →* Equiv.Perm (Q.FlatProjectiveSection k (v k) (hv k))}
    (_hρ : ∀ k, Q.IsQuantumRepresentation k (v k) Sg μ hg hn hμ (hv k) (ρ k) hP) : Prop :=
  DetectsNontrivial (fun (φ : Surface.Mod Sg.orientation P) (φ₀ : Surface.Mod Sg.orientation ∅) =>
    ∃ (f : Surface.diffeoGroup Sg.orientation P) (f₀ : Surface.diffeoGroup Sg.orientation ∅),
      (f₀ : S ≃ₜ S) = f ∧ QuotientGroup.mk f = φ ∧ QuotientGroup.mk f₀ = φ₀) ρ

end QuantumRep.SUn.QuantumModuli

end
