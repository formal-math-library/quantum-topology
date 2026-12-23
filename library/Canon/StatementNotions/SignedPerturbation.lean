/-
The maps over the integers between the groups of one diagram for two choices of the analytic data.
-/
import Canon.FloerApplications.ContactIndependence.ImageOrientation
import Canon.FloerApplications.ContactIndependence.SignedSystem
import Canon.FloerAnalysis.Domain
import Canon.FloerAnalysis.Naturality.SmallPerturbation

/-!
# Changes of the analytic choices over the integers

The Floer groups of an admissible embedded diagram, of every flavour, are formed with a complex
structure `j` of its surface and a generic path `J` of nearly symmetric almost complex structures.
Any two choices `(j, J)` and `(j', J')` are joined by isomorphisms `Φ`.  For one `j` they count the
strips of a family that leads from `J` to `J'`.  If `j` moves by little, the complex remains
unchanged, and its orientations are carried along; the symmetric products for the complex structures
on the way are different manifolds, identified by diffeomorphisms that are isotopic to the identity
of the embedded surface.  In general `Φ` is a composite of such maps.

## Main definitions

* `StatementNotions.IsSignedStripCount o J J' m U`: the map `m` counts the strips of a family in `U`
  that leads from the path `J` to the path `J'`, with signs.
* `StatementNotions.IsTransportAlong L o o'`: the system of orientations `o'` is `o` transported along
  the paths `L τ` of almost complex structures.
* `StatementNotions.IsSignedPerturbation o o' e`: the map `e` of Floer groups is a `Φ`, for the
  systems of orientations `o` and `o'`.
-/

open FarFloer.ContactIndependence FloerAnalysis HeegaardFloer Set

open scoped Manifold ContDiff Polynomial

noncomputable section

namespace StatementNotions

section Transport

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {𝒥 𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M)}
  {Tα Tβ : Set M}

/-- The system `o'` orients the operators for the path `L 1` of almost complex structures by
*transport* of the orientations that `o` gives to those for `L 0`, along paths `L τ`, `0 ≤ τ ≤ 1`.
At every point one form tames all members of the path `L τ`, and the tangent spaces of `Tα` and `Tβ`
are isotropic for these forms.

See more: standard textbooks
Convention: the orientations are those of the determinant lines of the Cauchy-Riemann operators over strips, given as signs of framings; the paths are confined to structures that one form at each point tames, with both tori isotropic, so that the tori are totally real for all of them; `o` and `o'` may be systems for more paths, of which `L 0` and `L 1` alone are compared. -/
def IsTransportAlong (L : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M) (o : CoherentOrientation 𝒥 Tα Tβ)
    (o' : CoherentOrientation 𝒥' Tα Tβ) : Prop :=
  ContinuousOn L (Icc 0 1) ∧
    (∀ τ ∈ Icc (0 : ℝ) 1, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (L τ) ∧
      ∀ x : M, ∃ β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ,
        (∀ v, β v v = 0) ∧ (∀ r ∈ Icc (0 : ℝ) 1, ∀ v ≠ 0, 0 < β v (L τ r x v)) ∧
        ∀ T ∈ ({Tα, Tβ} : Set (Set M)),
          x ∈ T → ∀ v ∈ tangentVectors T x, ∀ w ∈ tangentVectors T x, β v w = 0) ∧
    ∀ (x y : ↥(Tα ∩ Tβ)) (φ : WhitneyClass Tα Tβ (x : M) y) (r : StripRep d M)
      (b b' : StripBorder d) (σ : ℤˣ), r.IsOver φ →
      SingularInstanton.TransportSign (fun τ => r.operator (L τ)) (stripSections d) (stripTargets d)
        (stripForms d) b b' σ → o'.sign φ (L 1) r b' = σ * o.sign φ (L 0) r b

end Transport

/-- Between the tuples of `G` only constant discs of the path `J` have Maslov index at most zero,
among those *into which a strip that counts for the flavour* `f` *can break*: their multiplicities
are not greater than those of a class of index zero or one that leads from a level `i` of `f` to a
level `j`, as its multiplicity at the basepoint `z` is `i - j`. -/
def HasNoLowDiscs (f : Flavour) {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} (a b : Fin d → Set S) (z : S)
    (G : Set (SymmetricProductSpace S d))
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) : Prop :=
  ∀ x ∈ G, ∀ y ∈ G, ∀ (φ : WhitneyClass (torus a) (torus b) x y), ∀ μ ≤ (0 : ℤ),
    IsMaslovIndex a b φ μ →
    (∃ x' ∈ G, ∃ y' ∈ G, ∃ ψ : WhitneyClass (torus a) (torus b) x' y',
      (IsMaslovIndex a b ψ 0 ∨ IsMaslovIndex a b ψ 1) ∧
        (∃ i ∈ f.levels, ∃ j ∈ f.levels, IsClassMultiplicity a b z ψ (i - j)) ∧
        ∀ p ∉ ⋃ i, a i ∪ b i, ∀ m n, IsClassMultiplicity a b p φ m → IsClassMultiplicity a b p ψ n →
          m ≤ n) →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x y φ, ∀ p, u p = x

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}

section Deformation

variable {D D' : AnalyticDiagram X.orientation} {E : ℝ → AnalyticDiagram X.orientation}

/-- The choices `(E t, K t)`, `0 ≤ t ≤ 1`, of a complex structure `j_t` and a path `J^t` for the
embedded diagram of the record `D` undergo *small changes*, under which the complex of the flavour
`f` and the `Spin^c` structure `s` remains the same.  They depend smoothly on `t`.  Every `J^t` is
nearly symmetric for `j_t`, for some area form, and is `Sym(j_t)` on the set `V`.  At every `t` the
discs into which a strip that counts can break have positive index, but for constant ones.  The
identity of the embedded surface is a diffeomorphism `h t`, and `F t` is the same on unordered
tuples. -/
def AreSmallChanges (f : Flavour) (s : X.SpinClass) (K : ∀ t, (E t).StructurePath)
    (h : ∀ t, D.Surface ≃ₜ (E t).Surface) (F : ∀ t, D.SymProduct → (E t).SymProduct)
    (V : Set D.SymProduct) : Prop :=
  (∀ t ∈ Icc (0 : ℝ) 1, IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) D (E t) (h t) ∧
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (h t) ∧ (∀ x, Carries (h t) x (F t x)) ∧
    IsLocalDiffeomorphOn 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) 𝓘(ℝ, Fin ((E t).genus + 1 - 1) → ℂ) ∞
      (F t) (repeatedTuples D.Surface (D.genus + 1 - 1))ᶜ ∧
    MapsTo (F t) V (E t).nearDiagonal ∧
    (∀ r ∈ Icc (0 : ℝ) 1, IsNearlySymmetric (range ∘ (E t).lower) (range ∘ (E t).upper)
      (E t).marked (E t).nearDiagonal (E t).metric (K t r)) ∧
    HasNoLowDiscs f (range ∘ (E t).lower) (range ∘ (E t).upper) (E t).basepoint
      (Subtype.val '' (E t).spinGenerators s) (K t)) ∧
  DependsSmoothly (E := ℂ) (E' := fun _ => ℂ) (Y := fun t => (E t).Surface) (fun t => h t)
    (fun _ _ => Complex.I • ContinuousLinearMap.id ℝ ℂ) (Icc (0 : ℝ) 1) univ ∧
  DependsSmoothly (E := Fin (D.genus + 1 - 1) → ℂ)
    (E' := fun p : ℝ × ℝ => Fin ((E p.1).genus + 1 - 1) → ℂ)
    (Y := fun p => (E p.1).SymProduct) (fun p => F p.1) (fun p => K p.1 p.2)
    (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (repeatedTuples D.Surface (D.genus + 1 - 1))ᶜ

/-- The choices `(E t, K t)`, `0 ≤ t ≤ 1`, for one embedded diagram are a *deformation by small
changes*, with one open neighbourhood `V` of the diagonal on which every `J^t` is `Sym(j_t)`. -/
def IsSmallDeformation (f : Flavour) (s : X.SpinClass) (K : ∀ t, (E t).StructurePath)
    (h : ∀ t, (E 0).Surface ≃ₜ (E t).Surface) : Prop :=
  ∃ (F : ∀ t, (E 0).SymProduct → (E t).SymProduct) (V : Set (E 0).SymProduct), IsOpen V ∧
    repeatedTuples (E 0).Surface ((E 0).genus + 1 - 1) ⊆ V ∧ AreSmallChanges f s K h F V

/-- The choices `(D', J')` of a complex structure and a path for one embedded diagram are joined to
the choices `(D, J)` by small changes. -/
def AreJoinedBySmallChanges (f : Flavour) (s : X.SpinClass) (J : D.StructurePath)
    (J' : D'.StructurePath) : Prop :=
  ∃ (E : ℝ → AnalyticDiagram X.orientation) (K : ∀ t, (E t).StructurePath)
    (h : ∀ t, D.Surface ≃ₜ (E t).Surface) (F : ∀ t, D.SymProduct → (E t).SymProduct)
    (V : Set D.SymProduct), IsOpen V ∧ repeatedTuples D.Surface (D.genus + 1 - 1) ⊆ V ∧
    (⟨E 0, K 0⟩ : (C : AnalyticDiagram X.orientation) × C.StructurePath) = ⟨D, J⟩ ∧
    (⟨E 1, K 1⟩ : (C : AnalyticDiagram X.orientation) × C.StructurePath) = ⟨D', J'⟩ ∧
    AreSmallChanges f s K h F V

/-- The identification `Φ` of the symmetric products of two records of one embedded diagram, whose
surfaces are identified by `h`, differs from `h` near the diagonal only.  Read through `h` it is
joined to the identity by bijections that move only points near the diagonal: those of the
components of the given neighbourhood that meet it. -/
def IsIdentificationOver (h : D.Surface ≃ₜ D'.Surface) (Φ : D.SymProduct → D'.SymProduct) : Prop :=
  ∃ G : ℝ → D.SymProduct → D.SymProduct,
    ContinuousOn (fun p : ℝ × D.SymProduct => G p.1 p.2) (Icc 0 1 ×ˢ univ) ∧
    (∀ τ ∈ Icc (0 : ℝ) 1, Function.Bijective (G τ) ∧
      ∀ x, Disjoint (connectedComponentIn D.nearDiagonal x)
        (repeatedTuples D.Surface (D.genus + 1 - 1)) → G τ x = x) ∧
    (∀ x, G 0 x = x) ∧ ∀ x, Carries h (G 1 x) (Φ x)

/-- The system of orientations `o'` is `o` *carried along the choices* `(E t, K t)`, `0 ≤ t ≤ 1`,
for one embedded diagram, whose surfaces are identified by `h t`.  Identifications `Φ t` over `h t`
carry paths `L t` of almost complex structures, on the symmetric product of `E 0`, to the paths
`K t`.  Transport along the `L t` takes `o` to a system `O`, and `o'` is the image of `O`. -/
def IsCarriedAlong (K : ∀ t, (E t).StructurePath) (h : ∀ t, (E 0).Surface ≃ₜ (E t).Surface)
    (o : (E 0).Orientations) (o' : (E 1).Orientations) : Prop :=
  ∃ (Φ : ∀ t, (E 0).SymProduct ≃ₘ^∞⟮𝓘(ℝ, Fin ((E 0).genus + 1 - 1) → ℂ),
      𝓘(ℝ, Fin ((E t).genus + 1 - 1) → ℂ)⟯ (E t).SymProduct) (L : ℝ → (E 0).StructurePath)
    (O : CoherentOrientation {L 1} (torus (range ∘ (E 0).lower)) (torus (range ∘ (E 0).upper))),
    (∀ t ∈ Icc (0 : ℝ) 1, IsIdentificationOver (h t) (Φ t) ∧
      ∀ r ∈ Icc (0 : ℝ) 1, CarriesField (Φ t) (L t r) (K t r)) ∧
    L 0 = K 0 ∧ IsTransportAlong L o O ∧ IsImageOrientation (Φ 1) (L 1) (K 1) O o'

end Deformation

variable {D : AnalyticDiagram X.orientation}

/-- The linear map `m` of Floer groups over the integers is a *signed count of strips*: the map in
homology that a generic family in the set `U` of structures, leading from the path `J` to the path
`J'` of one diagram, defines.  The map of chains sends `[x, i]` to the combination of the
`[y, i - n]` with coefficients the signed numbers of the strips of index zero from `x` to `y` with
multiplicity `n` at the basepoint.  The signs are those of one system `o` of orientations, which is
also that of both groups.

See more: ozsvath-szabo-holomorphic-disks p.48
Convention: every flavour; a sum with infinitely many terms is zero; `U` is an argument, as for `IsStripFamily`: on p.48 it is the open set of Theorem 3.15, and by default the family of nearly symmetric structures is confined to no smaller set, as on p.95; a relation, since it is a theorem that a generic family exists, that its map does not depend on it, and that the map is an isomorphism. -/
def IsSignedStripCount (o : D.Orientations) (J J' : D.StructurePath)
    (m : D.integralHomology o J f (D.spinGenerators s) →ₗ[ℤ[X]]
      D.integralHomology o J' f (D.spinGenerators s))
    (U : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct) := univ) : Prop :=
  ∃ (T : ℝ) (K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct),
    IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric U J J' T K ∧
    IsRegularStripFamily (range ∘ D.lower) (range ∘ D.upper) K ∧
    InducesOnHomology (Finsupp.linearCombination ℤ fun p : D.spinGenerators s × f.levels =>
      ∑ᶠ q : D.spinGenerators s × f.levels, Finsupp.single q
        (signedStripCount D.basepoint o J K T p.1.1 q.1.1 ((p.2 : ℤ) - q.2))) m

/-- The Floer group over the integers at the vertex `n`, for the system of orientations `o`. -/
abbrev integralGroup (n : FloerVertex X f s) (o : n.diagram.Orientations) : ModuleCat ℤ[X] :=
  n.diagram.integralHomology o n.path f (n.diagram.spinGenerators s)

/-- The isomorphism `e` of Floer groups of flavour `f` over the integers is *a map `Φ` of a change
of the analytic choices*, from the complex structure and the generic path `(j, J)` at the vertex `n`
to those `(j', J')` at `n'`, for one admissible embedded diagram and the systems of orientations `o`
and `o'`.  It is a composite of maps of two kinds:

* with the complex structure and the system of orientations fixed, the signed count of the strips
  of index zero for a generic family `J_{s,t}` from `J` to `J'`, in an open set `U` of nearly
  symmetric structures as in the theorem on boundary degenerations;
* for a deformation of `(j, J)` into `(j', J')` by small changes, under which the complex remains
  unchanged, and the system of orientations carried along it, the identity of the generators, which
  are the same tuples of points of the embedded surface.

See more: ozsvath-szabo-holomorphic-disks p.50 ; ozsvath-szabo-holomorphic-disks p.48 ; jtz-naturality-mapping-class p.98
Convention: small perturbations of `(j, J)` are strung together to a smooth path without discs of index at most zero into which strips could break, so that the complex remains unchanged; that `Φ` respects the action of `Λ^*H₁(Y)/Tors` is a theorem (Lemma 6.2), not a clause; every flavour; a relation: that choices are joined, for `+` on strongly admissible diagrams, and determine `Φ` up to sign are theorems; one system of orientations serves all paths of one `j` and is carried to the next along tamed structures; `U` is any neighbourhood as for `FloerAnalysis.GenericPaths`. -/
inductive IsSignedPerturbation : ∀ {n n' : FloerVertex X f s} (o : n.diagram.Orientations)
    (o' : n'.diagram.Orientations), (integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o') → Prop
  /-- With one complex structure: the signed count of strips. -/
  | count {n : FloerVertex X f s} {J : n.diagram.StructurePath}
      {hJ : J ∈ GenericPaths n.diagram} {o : n.diagram.Orientations}
      {U : Set (EndomorphismField 𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ) n.diagram.SymProduct)}
      (hU : GenericPaths.IsNeighbourhoodFor n.diagram U)
      (e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup { n with path := J, mem_generic := hJ } o)
      (he : IsSignedStripCount o n.path J e.toLinearMap U) :
      IsSignedPerturbation (n' := { n with path := J, mem_generic := hJ }) o o e
  /-- Along small changes, which leave the complex unchanged: the identity of the generators. -/
  | unchanged {E : ℝ → AnalyticDiagram X.orientation} {K : ∀ t, (E t).StructurePath}
      {h : ∀ t, (E 0).Surface ≃ₜ (E t).Surface} (small : IsSmallDeformation f s K h)
      {hw : (E 0).inclusion (E 0).basepoint = X.basepoint} {hE : (E 0).IsAdmissibleFor f s}
      {hK : K 0 ∈ GenericPaths (E 0)} {hw' : (E 1).inclusion (E 1).basepoint = X.basepoint}
      {hE' : (E 1).IsAdmissibleFor f s} {hK' : K 1 ∈ GenericPaths (E 1)} {o : (E 0).Orientations}
      {o' : (E 1).Orientations} (ho : IsCarriedAlong K h o o')
      (e : integralGroup ⟨E 0, K 0, hw, hE, hK⟩ o ≃ₗ[ℤ[X]]
        integralGroup ⟨E 1, K 1, hw', hE', hK'⟩ o')
      (he : IsInducedBySignedRelation (Carries (h 1)) 1 o o' f (K 0) (K 1)
        ((E 0).spinGenerators s) ((E 1).spinGenerators s) e.toLinearMap) :
      IsSignedPerturbation (n := ⟨E 0, K 0, hw, hE, hK⟩) (n' := ⟨E 1, K 1, hw', hE', hK'⟩) o o' e
  /-- Composition. -/
  | trans {n n' n'' : FloerVertex X f s} {o : n.diagram.Orientations}
      {o' : n'.diagram.Orientations} {o'' : n''.diagram.Orientations}
      (e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o')
      (e' : integralGroup n' o' ≃ₗ[ℤ[X]] integralGroup n'' o'') (h : IsSignedPerturbation o o' e)
      (h' : IsSignedPerturbation o' o'' e') : IsSignedPerturbation o o'' (e.trans e')

end StatementNotions

end
