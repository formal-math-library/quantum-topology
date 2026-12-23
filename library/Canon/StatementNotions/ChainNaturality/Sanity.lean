/-
Tests for naturality maps and the conjugation involution.
-/
import Canon.HeegaardFloer.Conjugation.Sanity
import Canon.Lemmas.HeegaardFloer.Conjugation.Eta
import Canon.Lemmas.StatementNotions.ChainNaturality.TopLevel
import Canon.StatementNotions.ChainNaturality
import Canon.StatementNotions.ChainNaturality.Witnesses.LensPair
import Canon.StatementNotions.ChainNaturality.Witnesses.MovedTorus

/-!
# Tests for naturality maps and the conjugation involution

* Naturality maps are `F₂[U]`-equivariant chain maps.  They form the smallest class of maps that
  contains the chain maps of the elementary moves, with changes through regular choices in place of
  deformations, and is closed under composition and homotopy inverses.
* Examples on the three-sphere are a stabilisation, its inverse, a change of the complex structure
  and one of the marked points; a map that does not commute with the variable is none.
* A conjugation involution is an equivariant chain map to the complex of the same pair in the
  conjugate structure, and a homotopy equivalence if the maps of moves are.  In genus one of the
  sphere the identity is one; a map that does not commute with the variable is none, nor is `η` to a
  conjugate pair, from which no moves lead back.  On the lens space `L(3, 1)` one goes to a different
  structure.
-/

namespace StatementNotions.ChainNaturalitySanity

open FloerAnalysis HeegaardFloer ChainSystemSanity ConjugationSanity
open scoped Manifold ContDiff

section General

variable {X : BasedThreeManifold} {f : Flavour} {s s' : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {n n' : FloerVertex X f s}

/-- The chain maps assigned to an elementary move other than a deformation are naturality maps. -/
theorem isNaturalityMap_of_isChainMap (μ : ElementaryMove n n')
    (hμ : ∀ h, μ ≠ .deformation n n' h) {φ : n.Chains →ₗ[ZMod 2] n'.Chains}
    (hφ : μ.IsChainMap φ) : IsNaturalityMap n n' φ := by
  cases μ with
  | tautological _ _ d hd t =>
    obtain ⟨h, hh, hφ⟩ := hφ
    exact .diffeomorphism d hd h hh φ hφ
  | continuation => exact .continuation φ hφ
  | deformation _ _ h => exact absurd rfl (hμ h)
  | upper _ _ σ => exact .upper σ φ hφ
  | lower _ _ σ => exact .lower σ φ hφ
  | stabilisation _ _ K hs hK ε J' hst hl => exact .stabilisation K hs hK ε J' hst hl φ hφ
  | destabilisation _ _ K hs hK ε J' hst hl =>
    obtain ⟨ψ, hψ, hinv⟩ := hφ
    exact (IsNaturalityMap.stabilisation K hs hK ε J' hst hl ψ hψ).symm φ hinv

/-- Naturality maps are `F₂[U]`-equivariant chain maps. -/
theorem isEquivariantChainMap {φ : n.Chains →ₗ[ZMod 2] n'.Chains} (h : IsNaturalityMap n n' φ) :
    IsEquivariantChainMap n.chainU n.chainDifferential n'.chainU n'.chainDifferential φ := by
  induction h with
  | refl n => exact isEquivariantChainMap_id _ _
  | lower σ φ hφ => exact isEquivariantChainMap_of_isChainMap (.lower _ _ σ) hφ
  | upper σ φ hφ => exact isEquivariantChainMap_of_isChainMap (.upper _ _ σ) hφ
  | stabilisation K hs hK ε J' hst hl φ hφ =>
    exact isEquivariantChainMap_of_isChainMap (.stabilisation _ _ K hs hK ε J' hst hl) hφ
  | diffeomorphism _ _ _ _ φ hφ => exact hφ.1
  | continuation φ hφ => exact isEquivariantChainMap_of_isContinuationChainMap _ _ _ hφ
  | perturbation _ _ _ φ hφ => exact hφ.1
  | symm _ ψ hψ _ => exact hψ.2.1
  | trans _ _ ih ih' => exact isEquivariantChainMap_comp ih ih'

/-- The class `C` of maps between the complexes of Heegaard pairs contains the identities, the chain
maps of elementary moves other than deformations and the maps homotopic to `[x, i] ↦ [x, i]` for
changes through regular choices, and is closed under composition and homotopy inverses. -/
structure IsMoveClass
    (C : ∀ m m' : FloerVertex X f s, (m.Chains →ₗ[ZMod 2] m'.Chains) → Prop) : Prop where
  id : ∀ m, C m m LinearMap.id
  move : ∀ m m' (μ : ElementaryMove m m') χ, (∀ h, μ ≠ .deformation m m' h) → μ.IsChainMap χ →
    C m m' χ
  perturbation : ∀ m m' h χ, AreJoinedByRegularChoices s m.diagram m.path m'.diagram m'.path →
    IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) m.diagram m'.diagram h →
      m.AreHomotopic m' χ (sameGenerators f s h) → C m m' χ
  symm : ∀ m m' χ ψ, C m m' χ → m.IsHomotopyInverse m' χ ψ → C m' m ψ
  trans : ∀ m m' m'' χ χ', C m m' χ → C m' m'' χ' → C m m'' (χ' ∘ₗ χ)

/-- Naturality maps form the smallest of these classes. -/
theorem isNaturalityMap_iff {φ : n.Chains →ₗ[ZMod 2] n'.Chains} :
    IsNaturalityMap n n' φ ↔ ∀ C : ∀ m m' : FloerVertex X f s,
      (m.Chains →ₗ[ZMod 2] m'.Chains) → Prop, IsMoveClass C → C n n' φ := by
  refine ⟨fun h C hC => ?_, fun h => h (fun m m' χ => IsNaturalityMap m m' χ) {
    id _ := .refl _
    move _ _ μ _ hμ hχ := isNaturalityMap_of_isChainMap μ hμ hχ
    perturbation _ _ h χ hs hh hχ := .perturbation hs h hh χ hχ
    symm _ _ _ ψ h hψ := h.symm ψ hψ
    trans _ _ _ _ _ h h' := h.trans h' }⟩
  induction h with
  | refl n => exact hC.id n
  | lower σ φ hφ => exact hC.move _ _ (.lower _ _ σ) φ (fun _ => nofun) hφ
  | upper σ φ hφ => exact hC.move _ _ (.upper _ _ σ) φ (fun _ => nofun) hφ
  | stabilisation K hs hK ε J' hst hl φ hφ =>
    exact hC.move _ _ (.stabilisation _ _ K hs hK ε J' hst hl) φ (fun _ => nofun) hφ
  | diffeomorphism d hd h hh φ hφ =>
    exact hC.move _ _ (.tautological _ _ d hd ⟨h, hh⟩) φ (fun _ => nofun) ⟨h, hh, hφ⟩
  | @continuation n J hJ φ hφ =>
    exact hC.move _ _ (.continuation n J hJ) φ (fun _ => nofun) hφ
  | perturbation hs h hh φ hφ => exact hC.perturbation _ _ h φ hs hh hφ
  | symm _ ψ hψ ih => exact hC.symm _ _ _ ψ ih hψ
  | trans _ _ ih ih' => exact hC.trans _ _ _ _ _ ih ih'

/-- **Comparison with composites of elementary moves.** On a manifold where the chain maps of
deformations are naturality maps and those of changes through regular choices are composites along
elementary moves, the naturality maps are these composites. -/
theorem isNaturalityMap_iff_isChainMoveComposite
    (hd : ∀ (m m' : FloerVertex X f s) h χ,
      (ElementaryMove.deformation m m' h).IsChainMap χ → IsNaturalityMap m m' χ)
    (hp : ∀ (m m' : FloerVertex X f s) h χ,
      AreJoinedByRegularChoices s m.diagram m.path m'.diagram m'.path →
        m.AreHomotopic m' χ (sameGenerators f s h) → IsChainMoveComposite m m' χ)
    {φ : n.Chains →ₗ[ZMod 2] n'.Chains} : IsNaturalityMap n n' φ ↔ IsChainMoveComposite n n' φ := by
  refine ⟨fun h => isNaturalityMap_iff.1 h (fun m m' χ => IsChainMoveComposite m m' χ)
    ⟨.refl, fun _ _ μ χ _ hχ => .move μ χ hχ, fun m m' h χ hs _ hχ => hp m m' h χ hs hχ,
      fun _ _ _ ψ h hψ => h.symm ψ hψ, fun _ _ _ _ _ h h' => h.trans h'⟩, fun h => ?_⟩
  refine composite_induction (fun m m' χ => IsNaturalityMap m m' χ) .refl (fun m m' μ χ hχ => ?_)
    (fun _ _ _ ψ h hψ => h.symm ψ hψ) (fun _ _ _ _ _ h h' => h.trans h') h
  by_cases hμ : ∃ h, μ = .deformation m m' h
  · obtain ⟨h, rfl⟩ := hμ
    exact hd m m' h χ hχ
  · exact isNaturalityMap_of_isChainMap μ (fun h e => hμ ⟨h, e⟩) hχ

/-- At every pair a map homotopic to the identity is a naturality map. -/
theorem isNaturalityMap_of_areHomotopic_id {φ : n.Chains →ₗ[ZMod 2] n.Chains}
    (h : n.AreHomotopic n φ LinearMap.id) : IsNaturalityMap n n φ :=
  .diffeomorphism (BasedDiffeomorphism.id X) (BasedDiffeomorphism.isIsotopicToId_id X)
    (Homeomorph.refl _) (DiagramImageSanity.isTransport_id n.diagram n.path) φ
    (by rwa [SmallPerturbationSanity.sameGenerators_refl])

variable (X f s) in
/-- The chain maps of moves and of changes through regular choices have homotopy inverses. -/
def MovesAreInvertible : Prop :=
  ∀ (m m' : FloerVertex X f s) χ, (∃ μ : ElementaryMove m m', μ.IsChainMap χ) ∨
    AreJoinedByRegularChoices s m.diagram m.path m'.diagram m'.path ∧
      (∃ h, m.AreHomotopic m' χ (sameGenerators f s h)) → ∃ ψ, m.IsHomotopyInverse m' χ ψ

/-- If the chain maps of moves and of changes through regular choices have homotopy inverses,
naturality maps are homotopy equivalences. -/
theorem exists_isHomotopyInverse (H : MovesAreInvertible X f s)
    {φ : n.Chains →ₗ[ZMod 2] n'.Chains} (h : IsNaturalityMap n n' φ) :
    ∃ ψ, n.IsHomotopyInverse n' φ ψ :=
  isNaturalityMap_iff.1 h (fun m m' χ => ∃ ψ, m.IsHomotopyInverse m' χ ψ) {
    id _ := ⟨LinearMap.id, isEquivariantHomotopyInverse_id _ _⟩
    move m m' μ χ _ hχ := H m m' χ (.inl ⟨μ, hχ⟩)
    perturbation m m' h χ hs _ hχ := H m m' χ (.inr ⟨hs, h, hχ⟩)
    symm _ _ χ _ _ hψ := ⟨χ, isEquivariantHomotopyInverse_symm hψ⟩
    trans := fun _ _ _ _ _ ⟨χ', hχ⟩ ⟨ξ', hξ⟩ =>
      ⟨χ' ∘ₗ ξ', isEquivariantHomotopyInverse_comp hχ hξ⟩ }

/-- Under the same hypothesis zero is no naturality map at a pair of genus zero with a generator. -/
theorem not_isNaturalityMap_zero (H : MovesAreInvertible X f s) (h0 : n.diagram.genus = 0)
    (x : n.diagram.spinGenerators s) (i : f.levels) :
    ¬ IsNaturalityMap n n 0 := fun h => by
  obtain ⟨ψ, -, -, hψ, -⟩ := exists_isHomotopyInverse H h
  rw [LinearMap.comp_zero] at hψ
  exact not_areHomotopic_id_zero n h0 x i (homotopic_symm hψ)

/-- A map homotopic to a naturality map with a homotopy inverse is a naturality map. -/
theorem isNaturalityMap_of_areHomotopic {φ κ : n.Chains →ₗ[ZMod 2] n'.Chains}
    {ψ : n'.Chains →ₗ[ZMod 2] n.Chains} (h : IsNaturalityMap n n' φ)
    (hψ : n.IsHomotopyInverse n' φ ψ) (hκ : n.AreHomotopic n' κ φ) : IsNaturalityMap n n' κ := by
  refine (h.symm ψ hψ).symm κ ⟨hψ.2.1, hκ.1, homotopic_trans ?_ hψ.2.2.2,
    homotopic_trans (homotopic_comp hκ hψ.2.1) hψ.2.2.1⟩
  obtain ⟨h₁, h₂, H, hU, hH⟩ := hκ
  refine ⟨isEquivariantChainMap_comp hψ.2.1 h₁, isEquivariantChainMap_comp hψ.2.1 h₂, H ∘ₗ ψ,
    ?_, ?_⟩
  · rw [LinearMap.comp_assoc, hψ.2.1.1, ← LinearMap.comp_assoc, hU, LinearMap.comp_assoc]
  · rw [← LinearMap.sub_comp, hH, LinearMap.add_comp, LinearMap.comp_assoc, LinearMap.comp_assoc,
      LinearMap.comp_assoc, hψ.2.1.2]

end General

section Sphere

open SphereVertices
open StabilisationExample (baseSphere)

/-- Example: for every flavour the three-sphere has a pair of genus zero and its stabilisation of
genus one; their one generator at each level goes to the one at that level under a naturality map,
and there is one back. -/
theorem exists_isNaturalityMap_stabilisation (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier) :
    ∃ (n n' : FloerVertex baseSphere f s) (φ : n.Chains →ₗ[ZMod 2] n'.Chains)
      (ψ : n'.Chains →ₗ[ZMod 2] n.Chains), n.diagram.genus = 0 ∧ n'.diagram.genus = 1 ∧
        IsNaturalityMap n n' φ ∧ IsNaturalityMap n' n ψ ∧
        Nonempty (n.diagram.spinGenerators s) ∧ Nonempty (n'.diagram.spinGenerators s) ∧
        ∀ x y (i : f.levels), φ (Finsupp.single (x, i) 1) = Finsupp.single (y, i) (1 : ZMod 2) := by
  obtain ⟨n, n', K, hs, hK, ε, J', hst, hl, φ, ψ, h0, h1, hφ, -, -, hx, hy, hv, hψ, -⟩ :=
    exists_isStabilisationChainMap f s
  exact ⟨n, n', φ, ψ, h0, h1, .stabilisation K hs hK ε J' hst hl φ hφ,
    isNaturalityMap_of_isChainMap (.destabilisation n n' K hs hK ε J' hst hl) (fun _ => nofun) hψ,
    hx, hy, hv⟩

/-- Example: for every flavour there are two pairs of the three-sphere with one embedded diagram
and different complex structures of its surface, and a naturality map that carries the one
generator at each level to the one at that level. -/
theorem exists_isNaturalityMap_perturbation (f : Flavour) :
    ∃ (X : BasedThreeManifold) (s : X.SpinClass) (n n' : FloerVertex X f s)
      (φ : n.Chains →ₗ[ZMod 2] n'.Chains), IsNaturalityMap n n' φ ∧
        (∃ h : n.diagram.Surface ≃ₜ n'.diagram.Surface, ¬ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h ∧
          IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) n.diagram n'.diagram h) ∧
        Nonempty (n.diagram.spinGenerators s) ∧ Nonempty (n'.diagram.spinGenerators s) ∧
        ∀ x y (i : f.levels), φ (Finsupp.single (x, i) 1) = Finsupp.single (y, i) (1 : ZMod 2) := by
  obtain ⟨X, s, n, n', h, hs, hh, hd, hφ, hx, hy, hv⟩ := MovedTorus.exists_vertices f
  exact ⟨X, s, n, n', _, .perturbation hs h hh _ hφ, ⟨h, hd, hh⟩, hx, hy, hv⟩

/-- Example: two pairs of the three-sphere with one diagram, complex structure and path that differ
in their marked points have a naturality map that keeps every `[x, i]`. -/
theorem exists_isNaturalityMap_marked :
    ∃ (n n' : FloerVertex baseSphere Flavour.minus frameClass) (φ : n.Chains →ₗ[ZMod 2] n'.Chains),
      n.diagram.inclusion '' n.diagram.marked ≠ n'.diagram.inclusion '' n'.diagram.marked ∧
        IsNaturalityMap n n' φ ∧ Nonempty (n.diagram.spinGenerators frameClass) ∧
        ∀ x y i, φ (Finsupp.single (x, i) 1) = Finsupp.single (y, i) (1 : ZMod 2) := by
  obtain ⟨J, hJ⟩ := GenericPaths.nonempty_of_genus_eq_zero SphereDiagram.analyticDiagram rfl
  have : PreconnectedSpace SphereDiagram.analyticDiagram.Surface :=
    inferInstanceAs (PreconnectedSpace (OnePoint ℂ))
  have : PreconnectedSpace twoMarked.Surface := inferInstanceAs (PreconnectedSpace (OnePoint ℂ))
  let n : FloerVertex baseSphere Flavour.minus frameClass :=
    ⟨SphereDiagram.analyticDiagram, J, rfl, isAdmissibleFor_of_genus_eq_zero _ rfl _ _, hJ⟩
  let n' : FloerVertex baseSphere Flavour.minus frameClass :=
    ⟨twoMarked, J, rfl, isAdmissibleFor_of_genus_eq_zero _ rfl _ _,
      (GenericPaths.eq_of_genus_eq_zero twoMarked rfl).symm ▸ hJ.1⟩
  have ht : IsTransport (BasedDiffeomorphism.id baseSphere).toDiffeomorph n.diagram n.path
      n'.diagram n'.path (Homeomorph.refl _) := DiagramImageSanity.isTransport_id n.diagram n.path
  have hid : sameGenerators (D := n.diagram) (D' := n'.diagram) Flavour.minus frameClass
      (Homeomorph.refl _) = LinearMap.id :=
    levelMap_carries_id (D := n.diagram) (n.diagram.spinGenerators frameClass) _
  have hone : ∀ x y : n.diagram.spinGenerators frameClass, x = y := fun _ _ =>
    Subtype.ext (Subtype.ext ((SphereDiagram.subsingleton_symmetricProduct _).elim _ _))
  refine ⟨n, n', LinearMap.id, fun h => ?_, .diffeomorphism _
    (BasedDiffeomorphism.isIsotopicToId_id _) _ ht _ ?_,
    ⟨⟨_, SphereDiagram.spinGenerators_nonempty.some_mem⟩⟩, fun x y i => ?_⟩
  · obtain ⟨z, hz, e⟩ := h.ge ⟨OnePoint.infty, Or.inr rfl, rfl⟩
    have hz' : z = OnePoint.infty := SphereDiagram.isEmbedding_embed.injective e
    exact OnePoint.infty_ne_coe (0 : ℂ) (hz'.symm.trans hz)
  · rw [hid]
    exact homotopic_refl (isEquivariantChainMap_id n.chainU n.chainDifferential)
  · exact congrArg (fun x => Finsupp.single (x, i) (1 : ZMod 2)) (hone x y)

/-- Non-example: at a pair of genus zero of the three-sphere the identity of the minus complex is a
naturality map, and the map that moves every `[x, i]` to the top level is none. -/
theorem exists_not_isNaturalityMap :
    ∃ (X : BasedThreeManifold) (s : X.SpinClass) (n : FloerVertex X Flavour.minus s),
      n.diagram.genus = 0 ∧ IsNaturalityMap n n LinearMap.id ∧
        ¬ IsNaturalityMap n n (Finsupp.lmapDomain (ZMod 2) (ZMod 2) fun p =>
          (p.1, ⟨-1, show (-1 : ℤ) < 0 by norm_num⟩)) := by
  obtain ⟨n, -, -, -, h0, -, -, -, ⟨x⟩, -⟩ :=
    exists_isNaturalityMap_stabilisation Flavour.minus frameClass
  exact ⟨_, _, n, h0, .refl n, fun h =>
    ChainNaturality.not_isEquivariantChainMap_top n n x id (isEquivariantChainMap h)⟩

/-- Non-example: between the ends of a stabilisation of the three-sphere not every linear map is a
naturality map. -/
theorem exists_stabilisation_not_isNaturalityMap :
    ∃ (n n' : FloerVertex baseSphere Flavour.minus frameClass)
      (K : StabilisationDatum n.diagram n.path) (ε : ℝ) (J' : n'.diagram.StructurePath)
      (φ : n.Chains →ₗ[ZMod 2] n'.Chains), n.diagram.IsAdmissibleFor Flavour.minus frameClass ∧
        K.IsGeneralPosition frameClass ∧ IsStretchedStabilisation K ε n'.diagram J' ∧
        IsLongNeck K ε frameClass J' ∧ ¬ IsNaturalityMap n n' φ := by
  obtain ⟨n, n', K, hs, hK, ε, J', hst, hl, -, -, -, -, -, -, -, ⟨x⟩, ⟨y⟩, -⟩ :=
    exists_isStabilisationChainMap Flavour.minus frameClass
  exact ⟨n, n', K, ε, J', _, hs, hK, hst, hl, fun h =>
    ChainNaturality.not_isEquivariantChainMap_top n n' x (fun _ => y) (isEquivariantChainMap h)⟩

end Sphere

section Involution

variable {X : BasedThreeManifold} {f : Flavour} {s s' : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {n : FloerVertex X f s} {m : FloerVertex X f s'}

/-- A conjugation involution is an equivariant chain map to the complex of the same pair, diagram
and path, in the conjugate structure. -/
theorem values_of_isConjugationInvolution {ι : n.Chains →ₗ[ZMod 2] m.Chains}
    (h : IsConjugationInvolution n m ι) :
    SmoothEulerStructure.conj s = s' ∧
      (⟨m.diagram, m.path⟩ : (D : AnalyticDiagram X.orientation) × D.StructurePath) =
        ⟨n.diagram, n.path⟩ ∧
      IsEquivariantChainMap n.chainU n.chainDifferential m.chainU m.chainDifferential ι :=
  let ⟨_, _, _, _, _, hι⟩ := h.2.2
  ⟨h.1, h.2.1, hι.1⟩

/-- A map homotopic to a conjugation involution is a conjugation involution. -/
theorem isConjugationInvolution_of_areHomotopic {ι κ : n.Chains →ₗ[ZMod 2] m.Chains}
    (h : IsConjugationInvolution n m ι) (hκ : n.AreHomotopic m κ ι) :
    IsConjugationInvolution n m κ :=
  let ⟨hs, hm, n', k, Φ, hc, hΦ, hι⟩ := h
  ⟨hs, hm, n', k, Φ, hc, hΦ, homotopic_trans hκ hι⟩

/-- **Comparison with conjugation maps along elementary moves.** Where the naturality maps are the
composites of the chain maps of elementary moves, the conjugation involutions are the maps `η`
followed by such composites. -/
theorem isConjugationInvolution_iff
    (hm : ∀ (n' : FloerVertex X f s') Φ, IsNaturalityMap n' m Φ ↔ IsChainMoveComposite n' m Φ)
    (ι : n.Chains →ₗ[ZMod 2] m.Chains) :
    IsConjugationInvolution n m ι ↔ n.IsConjugationMapTo m ι := by
  simp only [IsConjugationInvolution, FloerVertex.IsConjugationMapTo,
    FloerVertex.IsEtaFollowedByMoves, hm]

/-- If the chain maps of moves and of changes through regular choices have homotopy inverses,
conjugation involutions are homotopy equivalences. -/
theorem exists_isHomotopyInverse_of_isConjugationInvolution (H : MovesAreInvertible X f s')
    {ι : n.Chains →ₗ[ZMod 2] m.Chains} (h : IsConjugationInvolution n m ι) :
    ∃ κ, n.IsHomotopyInverse m ι κ := by
  obtain ⟨hs, -, n', k, Φ, hc, hΦ, hι⟩ := h
  have hs' : SmoothEulerStructure.conj s' = s := hs ▸ Conjugation.conj_conj_class s
  obtain ⟨Ψ, hΨ⟩ := exists_isHomotopyInverse H hΦ
  have hη : n.IsHomotopyInverse n' (n.conjugationIso n' k) (n'.conjugationIso n k.symm) := by
    refine ⟨hc.isEquivariantChainMap_conjugationIso hs hs',
      hc.symm.isEquivariantChainMap_conjugationIso hs' hs, ?_, ?_⟩
    · rw [hc.conjugationIso_comp hs hs']
      exact homotopic_refl (isEquivariantChainMap_id _ _)
    · rw [show n.conjugationIso n' k ∘ₗ n'.conjugationIso n k.symm = LinearMap.id by
        simpa using hc.symm.conjugationIso_comp hs' hs]
      exact homotopic_refl (isEquivariantChainMap_id _ _)
  obtain ⟨-, hκ, hl, hr⟩ := isEquivariantHomotopyInverse_comp hη hΨ
  exact ⟨_, hι.1, hκ, homotopic_trans (homotopic_comp hι hκ) hl,
    homotopic_trans (homotopic_precomp hι hκ) hr⟩

/-- Under the same hypothesis zero is no conjugation involution at a pair of genus zero with a
generator. -/
theorem not_isConjugationInvolution_zero (H : MovesAreInvertible X f s')
    (h0 : n.diagram.genus = 0) (x : n.diagram.spinGenerators s) (i : f.levels) :
    ¬ IsConjugationInvolution n m 0 := fun h => by
  obtain ⟨κ, -, -, hκ, -⟩ := exists_isHomotopyInverse_of_isConjugationInvolution H h
  rw [LinearMap.comp_zero] at hκ
  exact not_areHomotopic_id_zero n h0 x i (homotopic_symm hκ)

end Involution

section GenusOne

open ConjugateTorusPair

/-- Example: for every flavour and `Spin^c` structure of the three-sphere, at a pair of genus one
with a generator and no differential, `η` to a conjugate pair followed by a naturality map back is
the identity, so that the identity is a conjugation involution. -/
theorem exists_isConjugationInvolution_genusOne (f : Flavour)
    (s : ConjugateTorus.cliffordSphere.SpinClass) :
    ∃ (n n' : FloerVertex ConjugateTorus.cliffordSphere f s)
      (h : n.diagram.Surface ≃ₜ n'.diagram.Surface) (Φ : n'.Chains →ₗ[ZMod 2] n.Chains),
      n.diagram.genus = 1 ∧ Nonempty (n.diagram.spinGenerators s) ∧ n.chainDifferential = 0 ∧
        n.IsConjugate n' h ∧ IsNaturalityMap n' n Φ ∧
        Φ ∘ₗ n.conjugationIso n' h = LinearMap.id ∧ IsConjugationInvolution n n LinearMap.id := by
  obtain ⟨x⟩ := nonempty_generator f s
  have hs : SmoothEulerStructure.conj s = s :=
    SphereVectorField.subsingleton_vectorFieldClass.elim _ _
  set n := vertex f s with hn
  set n' := conjVertex f s with hn'
  have hc : n.IsConjugate n' ConjugateTorus.diagramSwap := isConjugate f s s
  obtain ⟨e, he, -⟩ := hc.exists_equiv hs hs
  have hg : ∀ a : n.diagram.spinGenerators s, a.1.1 = StabilisedVertex.crossing := fun a =>
    coe_generator (hz := ConjugateTorus.isComplexHeegaardDiagram_standard)
      (hy := ConjugateTorus.one_mem_away) a.1
  have hg' : ∀ a : n'.diagram.spinGenerators s, a.1.1 = StabilisedVertex.crossing := fun a =>
    coe_generator (hz := ConjugateTorus.isComplexHeegaardDiagram_conj)
      (hy := ConjugateTorus.one_mem_away) a.1
  have hone : ∀ a b : n.diagram.spinGenerators s, a = b := fun a b =>
    Subtype.ext (Subtype.ext ((hg a).trans (hg b).symm))
  let k : n'.diagram.Surface ≃ₜ n.diagram.Surface := Homeomorph.refl AngleTorus
  have hΦ : ∀ (b : n'.diagram.spinGenerators s) (i : f.levels),
      n'.carryTuples n k (Finsupp.single (b, i) 1) = Finsupp.single (x, i) 1 :=
    fun b i => carryTuples_single n' n _ b x (fun z => ⟨fun _ => hone _ _, fun _ =>
      (DiagramImageSanity.carries_id_iff _ _).2 ((hg z).trans (hg' b).symm)⟩) i
  have hchain : IsEquivariantChainMap n'.chainU n'.chainDifferential n.chainU n.chainDifferential
      (n'.carryTuples n k) := by
    refine ⟨?_, by
      rw [chainDifferential_eq_zero n (Or.inl rfl), chainDifferential_eq_zero n' (Or.inr rfl)]
      simp⟩
    refine Finsupp.lhom_ext' fun ⟨b, i⟩ => LinearMap.ext_ring ?_
    change n'.carryTuples n k (n'.chainU (Finsupp.single (b, i) 1)) =
      n.chainU (n'.carryTuples n k (Finsupp.single (b, i) 1))
    rw [hΦ]
    by_cases hi : (i : ℤ) - 1 ∈ f.levels
    · exact ((congrArg _ (FlavourSanity.lowerLevel_single b i ⟨_, hi⟩ rfl)).trans
        (hΦ b ⟨_, hi⟩)).trans (FlavourSanity.lowerLevel_single x i ⟨_, hi⟩ rfl).symm
    · exact ((congrArg _ (FlavourSanity.lowerLevel_single_eq_zero b i hi 1)).trans
        (map_zero _)).trans (FlavourSanity.lowerLevel_single_eq_zero x i hi 1).symm
  have hid : n'.carryTuples n k ∘ₗ n.conjugationIso n' ConjugateTorus.diagramSwap =
      LinearMap.id := by
    refine Finsupp.lhom_ext' fun ⟨a, i⟩ => LinearMap.ext_ring ?_
    change n'.carryTuples n k (n.conjugationIso n' ConjugateTorus.diagramSwap
      (Finsupp.single (a, i) 1)) = Finsupp.single (a, i) 1
    rw [conjugationIso_single hc hs ((he a _).2 rfl) i, hΦ, hone a x]
  have hn : IsNaturalityMap n' n (n'.carryTuples n k) :=
    .diffeomorphism exchangeBack isIsotopicToId_exchangeBack k isTransport_exchangeBack _
      (homotopic_refl hchain)
  refine ⟨n, n', ConjugateTorus.diagramSwap, n'.carryTuples n k, rfl, ⟨x⟩,
    chainDifferential_eq_zero n (Or.inl rfl), hc, hn, hid, hs, rfl, n',
    ConjugateTorus.diagramSwap, _, hc, hn, ?_⟩
  rw [hid]
  exact homotopic_refl (isEquivariantChainMap_id _ _)

/-- Non-example: at a pair of genus one of the three-sphere the map `η` to a conjugate pair is an
isomorphism of complexes and no conjugation involution, as no moves lead back to the pair. -/
theorem exists_conjugationIso_not_isConjugationInvolution (f : Flavour)
    (s : StabilisationExample.baseSphere.SpinClass) :
    ∃ (n n' : FloerVertex StabilisationExample.baseSphere f s)
      (h : n.diagram.Surface ≃ₜ n'.diagram.Surface), n.diagram.genus = 1 ∧ n.IsConjugate n' h ∧
        IsEquivariantChainMap n.chainU n.chainDifferential n'.chainU n'.chainDifferential
          (n.conjugationIso n' h) ∧ Function.Bijective (n.conjugationIso n' h) ∧
        ¬ IsConjugationInvolution n n' (n.conjugationIso n' h) := by
  obtain ⟨n', h, hc, -, -, hne, hη, hl, hr⟩ :=
    FloerTheory.ConjugationExample.exists_conjugate_pair f s
  exact ⟨_, n', h, rfl, hc, hη, Function.bijective_iff_has_inverse.2
    ⟨n'.conjugationIso _ h.symm, fun x => LinearMap.congr_fun hl x,
      fun x => LinearMap.congr_fun hr x⟩,
    fun hι => hne (congrArg (fun p => p.1.lowerBody) hι.2.1)⟩

/-- Non-example: at a pair of genus one of the three-sphere the identity of the minus complex is a
conjugation involution, and the map that moves every `[x, i]` to the top level is none. -/
theorem exists_not_isConjugationInvolution :
    ∃ (X : BasedThreeManifold) (s : X.SpinClass) (n : FloerVertex X Flavour.minus s),
      n.diagram.genus = 1 ∧ IsConjugationInvolution n n LinearMap.id ∧
        ¬ IsConjugationInvolution n n (Finsupp.lmapDomain (ZMod 2) (ZMod 2) fun p =>
          (p.1, ⟨-1, show (-1 : ℤ) < 0 by norm_num⟩)) := by
  obtain ⟨hu⟩ := SmoothEulerStructure.nonempty_unique_sphereThree
  obtain ⟨n, -, -, -, hg, ⟨x⟩, -, -, -, -, hid⟩ :=
    exists_isConjugationInvolution_genusOne Flavour.minus hu.default
  exact ⟨_, _, n, hg, hid, fun h =>
    ChainNaturality.not_isEquivariantChainMap_top n n x id
      (values_of_isConjugationInvolution h).2.2⟩

end GenusOne

/-- Example: on the lens space `L(3, 1)` a conjugation involution goes from one structure to
another, its conjugate. -/
theorem exists_isConjugationInvolution_ne (f : Flavour) :
    ∃ (X : BasedThreeManifold) (s s' : X.SpinClass) (n : FloerVertex X f s) (m : FloerVertex X f s')
      (ι : n.Chains →ₗ[ZMod 2] m.Chains), s ≠ s' ∧ IsConjugationInvolution n m ι := by
  obtain ⟨X, s, n, -, m, ι, -, -, hs, hι, -⟩ := LensInvolution.exists_isConjugationInvolution f
  exact ⟨X, s, _, n, m, ι, hs.symm, hι⟩

/-- Non-example: there no `η` goes to a conjugate pair at the same structure, so that the composite
`Φ ∘ η` is zero by default, and zero is no conjugation involution of that structure. -/
theorem exists_comp_eq_zero_not_isConjugationInvolution (f : Flavour) :
    ∃ (X : BasedThreeManifold) (s : X.SpinClass) (n n' : FloerVertex X f s)
      (h : n.diagram.Surface ≃ₜ n'.diagram.Surface) (Φ : n'.Chains →ₗ[ZMod 2] n.Chains),
      n.IsConjugate n' h ∧ IsNaturalityMap n' n Φ ∧ Φ ∘ₗ n.conjugationIso n' h = 0 ∧
        ¬ IsConjugationInvolution n n 0 := by
  obtain ⟨X, s, n, n', -, -, h, Φ, hs, -, hc, hΦ, h0⟩ :=
    LensInvolution.exists_isConjugationInvolution f
  exact ⟨X, s, n, n', h, Φ, hc, hΦ, by rw [h0, LinearMap.comp_zero], fun hι => hs hι.1⟩

end StatementNotions.ChainNaturalitySanity
