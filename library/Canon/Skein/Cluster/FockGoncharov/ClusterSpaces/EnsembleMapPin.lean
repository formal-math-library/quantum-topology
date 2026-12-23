import Canon.Skein.Cluster.FockGoncharov.ClusterSpaces.SpacesAndSchemes
import Canon.Skein.Cluster.FockGoncharov.ClusterSpaces.EnsembleSquares

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace ClusterEnsemble.LatticeSeed

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]

/-- A property `P` of seeds that every elementary seed transformation keeps, both ways, is kept
by a zigzag of seed steps (a path in the symmetrized quiver of seeds, each step run forwards or
backwards).
See more: fock-goncharov-cluster-ensembles, §1.2, unnumbered, where seeds related by sequences of
mutations and seed isomorphisms are treated as equivalent. The proof is by induction on the
path. -/
theorem iff_of_zigzag (P : LatticeSeed I Λ → Prop)
    (hP : ∀ {s t : LatticeSeed I Λ}, s.ClusterStep t → (P t ↔ P s))
    {a b : Quiver.Symmetrify (LatticeSeed I Λ)} (p : Quiver.Path a b) :
    P (Quiver.Symmetrify.of.obj a) ↔ P (Quiver.Symmetrify.of.obj b) := by
  induction p with
  | nil => exact Iff.rfl
  | cons p e ih =>
    refine ih.trans ?_
    rcases e with e | e
    · exact (hP e).symm
    · exact hP e

/-- A step-invariant property of seeds is kept by every morphism of the free groupoid on steps.
See more: fock-goncharov-cluster-ensembles, §1.2, unnumbered. -/
theorem iff_of_freeHom (P : LatticeSeed I Λ → Prop)
    (hP : ∀ {s t : LatticeSeed I Λ}, s.ClusterStep t → (P t ↔ P s))
    {x y : Quiver.FreeGroupoid (LatticeSeed I Λ)} (f : x ⟶ y) : P x.as ↔ P y.as := by
  induction f using Quot.inductionOn with
  | h p => exact iff_of_zigzag P hP p

/-- A step-invariant property of seeds is kept by every morphism of the cluster modular groupoid.
See more: fock-goncharov-cluster-ensembles, §1.2, unnumbered, where the cluster modular groupoid is
built from seed transformations; the proof reduces to morphisms of the free groupoid. -/
theorem iff_of_hom (P : LatticeSeed I Λ → Prop)
    (hP : ∀ {s t : LatticeSeed I Λ}, s.ClusterStep t → (P t ↔ P s))
    {x y : ClusterModularGroupoid I Λ} (f : x ⟶ y) : P x.as.as ↔ P y.as.as := by
  induction f using Quot.inductionOn with
  | h g => exact iff_of_freeHom P hP g

/-- A step-invariant property of seeds holds at every seed `t` of `G_{|i|}` iff it holds at `i`.
See more: fock-goncharov-cluster-ensembles, §1.2, unnumbered. The proof is by induction along the
preconnected component `G_{|i|}`, using that `P` is invariant under each cluster step. -/
theorem component_iff (P : LatticeSeed I Λ → Prop)
    (hP : ∀ {s t : LatticeSeed I Λ}, s.ClusterStep t → (P t ↔ P s))
    (s : LatticeSeed I Λ) (t : ClusterModularGroupoid.Component s) : P t.obj.as.as ↔ P s := by
  have h := isPreconnected_induction
    (fun j : ClusterModularGroupoid.Component s => P j.obj.as.as ↔ P s)
    (fun f hj => (iff_of_hom P hP ((ObjectProperty.ι _).map f)).symm.trans hj)
    (fun f hj => (iff_of_hom P hP ((ObjectProperty.ι _).map f)).trans hj)
    (j₀ := ⟨⟨⟨s⟩⟩, rfl⟩) Iff.rfl t
  exact h.elim id

/-- The regime of `p` is the same at every seed `t` of the component `G_{|i|}` as at `i`.
See more: fock-goncharov-cluster-ensembles, §1.2, unnumbered. This is `component_iff` applied to
`IntegralAll`, which is invariant under cluster steps. -/
theorem integralAll_component_iff (s : LatticeSeed I Λ) (t : ClusterModularGroupoid.Component s) :
    IntegralAll t.obj.as.as ↔ IntegralAll s :=
  component_iff IntegralAll (fun e => (ClusterStep.integralAll_iff e).symm) s t

/-- A morphism `F : A_{|i|} → X_{|i|}` of positive spaces is the projection `p` of the cluster
ensemble (Definition 1.10): it is the identity on the common coordinate groupoid `G_{|i|}`, so it
maps the `A`-torus of every seed `t` to the `X`-torus of the same seed, and there
`F_t^* X^v = A^{p_t^* v}` for all `v ∈ Λ`, with `p_t^* = pLattice t`, that is
`p^* X_i = ∏_j A_j^{ε_ij}` (under `IntegralAll`; off it `pLattice` takes floors).
See more: fock-goncharov-cluster-ensembles, §1.2, unnumbered, formula (11): p : Ai → Xi , p∗ Xi = ∏_{j ∈ I} Aj^{εij}. -/
def IsEnsembleMap {s : LatticeSeed I Λ} (F : (aPositiveSpace s).Hom (xPositiveSpace s)) : Prop :=
  F.μ = 𝟭 _ ∧ ∀ (t : (aPositiveSpace s).G) (v : Λ),
    PositiveMap.pullback (F.m.app t) (((xPositiveSpace s).ψ.obj (F.μ.obj t)).character v) =
      ((aPositiveSpace s).ψ.obj t).character (pLattice t.obj.as.as v)

/-- The projection of the cluster ensemble is strict (monomial): `φ_t := p_t^*`.
See more: fock-goncharov-cluster-ensembles, §1.2, unnumbered, formula (17) -/
theorem IsEnsembleMap.isStrict {s : LatticeSeed I Λ} {F : (aPositiveSpace s).Hom (xPositiveSpace s)}
    (h : IsEnsembleMap F) : F.IsStrict :=
  fun t => ⟨(pLattice t.obj.as.as).toAddMonoidHom, h.2 t⟩

/-- A class of seeds has at most one ensemble map: the chart formula fixes the pullbacks of all
characters, which fix a positive rational map (`PositiveMap.ext_character`).
See more: fock-goncharov-cluster-ensembles, Definition 1.10. -/
theorem IsEnsembleMap.eq {s : LatticeSeed I Λ} {F F' : (aPositiveSpace s).Hom (xPositiveSpace s)}
    (h : IsEnsembleMap F) (h' : IsEnsembleMap F') : F = F' := by
  obtain ⟨μ, m⟩ := F
  obtain ⟨μ', m'⟩ := F'
  obtain ⟨rfl, h⟩ := h
  obtain ⟨rfl, h'⟩ := h'
  refine congrArg (PositiveSpace.Hom.mk _) (NatTrans.ext (funext fun t => ?_))
  exact PositiveMap.ext_character (H₁ := t.obj.as.as.aPositive) (H₂ := t.obj.as.as.xPositive) _ _
    fun v => (h t v).trans (h' t v).symm

/-- A square `F a ⟶ G a` over an identity commutes.
See more: fock-goncharov-cluster-ensembles, §1.1, unnumbered (morphisms of positive spaces). -/
theorem square_id {C D : Type*} [Category C] [Category D] (F G : C ⥤ D) (a : C)
    (ma : F.obj a ⟶ G.obj a) : F.map (𝟙 a) ≫ ma = ma ≫ G.map (𝟙 a) := by
  rw [F.map_id, G.map_id, Category.id_comp, Category.comp_id]

/-- Two commuting squares paste along a composite.
See more: fock-goncharov-cluster-ensembles, §1.1, unnumbered (morphisms of positive spaces). -/
theorem square_comp {C D : Type*} [Category C] [Category D] (F G : C ⥤ D) {a b c : C}
    (q : a ⟶ b) (g : b ⟶ c) (ma : F.obj a ⟶ G.obj a) (mb : F.obj b ⟶ G.obj b)
    (mc : F.obj c ⟶ G.obj c) (hq : F.map q ≫ mb = ma ≫ G.map q)
    (hg : F.map g ≫ mc = mb ≫ G.map g) : F.map (q ≫ g) ≫ mc = ma ≫ G.map (q ≫ g) := by
  rw [F.map_comp, G.map_comp, Category.assoc, hg, ← Category.assoc, hq, Category.assoc]

/-- A commuting square over a morphism `f` of a groupoid commutes over its inverse.
See more: fock-goncharov-cluster-ensembles, §1.1, unnumbered (morphisms of positive spaces). -/
theorem square_groupoidInv {C D : Type*} [Groupoid C] [Category D] (F G : C ⥤ D) {a b : C}
    (f : a ⟶ b) (ma : F.obj a ⟶ G.obj a) (mb : F.obj b ⟶ G.obj b)
    (h : F.map f ≫ mb = ma ≫ G.map f) :
    F.map (Groupoid.inv f) ≫ ma = mb ≫ G.map (Groupoid.inv f) := by
  rw [Groupoid.inv_eq_inv, F.map_inv, G.map_inv, IsIso.inv_comp_eq, ← Category.assoc, h,
    Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- The square of a step `e : s → t` out of a seed with `P`, on the free groupoid.
See more: fock-goncharov-cluster-ensembles, §2.1, Lemma 2.1. Given components `m_t` in `Pos` and
squares `A(e) ≫ m_t = m_s ≫ X(e)` for steps out of seeds with `P`, this gives the square for
the image of the step `e` in the free groupoid. -/
theorem square_of_step (P : LatticeSeed I Λ → Prop)
    (m : ∀ t : LatticeSeed I Λ, PositiveTorus.Birational.toPos.obj (aStep.obj t) ⟶
      PositiveTorus.Birational.toPos.obj (xStep.obj t))
    (hm : ∀ {s t : LatticeSeed I Λ} (e : s.ClusterStep t), P s →
      PositiveTorus.Birational.toPos.map (aStep.map e) ≫ m t =
        m s ≫ PositiveTorus.Birational.toPos.map (xStep.map e))
    {s t : LatticeSeed I Λ} (e : s.ClusterStep t) (hs : P s) :
    (aFree ⋙ PositiveTorus.Birational.toPos).map ((Quiver.FreeGroupoid.of _).map e) ≫ m t =
      m s ≫ (xFree ⋙ PositiveTorus.Birational.toPos).map ((Quiver.FreeGroupoid.of _).map e) := by
  rw [Functor.comp_map, Functor.comp_map, aFree_map_of e, xFree_map_of e]
  exact hm e hs

/-- The squares of the free groupoid paste: if every elementary seed transformation out of a seed
with the step-invariant property `P` gives a square `A(e) ≫ m_t = m_s ≫ X(e)` in `Pos`, then so
does every morphism of the free groupoid on steps (a zigzag of steps) out of a seed with `P`.
See more: fock-goncharov-cluster-ensembles, §2.1, Lemma 2.1. -/
theorem square_of_freeHom (P : LatticeSeed I Λ → Prop)
    (hP : ∀ {s t : LatticeSeed I Λ}, s.ClusterStep t → (P t ↔ P s))
    (m : ∀ t : LatticeSeed I Λ, PositiveTorus.Birational.toPos.obj (aStep.obj t) ⟶
      PositiveTorus.Birational.toPos.obj (xStep.obj t))
    (hm : ∀ {s t : LatticeSeed I Λ} (e : s.ClusterStep t), P s →
      PositiveTorus.Birational.toPos.map (aStep.map e) ≫ m t =
        m s ≫ PositiveTorus.Birational.toPos.map (xStep.map e))
    {x y : Quiver.FreeGroupoid (LatticeSeed I Λ)} (f : x ⟶ y) (hx : P x.as) :
    (aFree ⋙ PositiveTorus.Birational.toPos).map f ≫ m y.as =
      m x.as ≫ (xFree ⋙ PositiveTorus.Birational.toPos).map f := by
  obtain ⟨x⟩ := x
  obtain ⟨y⟩ := y
  induction f using Quot.inductionOn with
  | h p =>
    change @Quiver.Path (Quiver.Symmetrify (LatticeSeed I Λ)) _ x y at p
    induction p with
    | nil =>
      exact square_id (aFree ⋙ PositiveTorus.Birational.toPos)
        (xFree ⋙ PositiveTorus.Birational.toPos) ((Quiver.FreeGroupoid.of _).obj x) (m x)
    | @cons c d p e ih =>
      have hc : P c := (iff_of_zigzag P hP p).1 hx
      rcases e with e | e
      · exact square_comp (aFree ⋙ PositiveTorus.Birational.toPos)
          (xFree ⋙ PositiveTorus.Birational.toPos)
          (Quot.mk _ p : (Quiver.FreeGroupoid.of (LatticeSeed I Λ)).obj x ⟶
            (Quiver.FreeGroupoid.of (LatticeSeed I Λ)).obj c)
          ((Quiver.FreeGroupoid.of (LatticeSeed I Λ)).map (X := c) (Y := d) e) (m x) (m c) (m d)
          ih
          (square_of_step P m hm _ hc)
      · have hd : P d := (hP e).1 hc
        exact square_comp (aFree ⋙ PositiveTorus.Birational.toPos)
          (xFree ⋙ PositiveTorus.Birational.toPos)
          (Quot.mk _ p : (Quiver.FreeGroupoid.of (LatticeSeed I Λ)).obj x ⟶
            (Quiver.FreeGroupoid.of (LatticeSeed I Λ)).obj c)
          (Groupoid.inv ((Quiver.FreeGroupoid.of (LatticeSeed I Λ)).map (X := d) (Y := c) e))
          (m x) (m c) (m d) ih
          (square_groupoidInv (aFree ⋙ PositiveTorus.Birational.toPos)
            (xFree ⋙ PositiveTorus.Birational.toPos)
            ((Quiver.FreeGroupoid.of (LatticeSeed I Λ)).map (X := d) (Y := c) e) (m d) (m c)
            (square_of_step P m hm e hd))

/-- The natural transformation `ψ_A ⟶ ψ_X` on `G_{|i|}` with components `m_t`, from squares on the
elementary seed transformations out of seeds with a step-invariant property `P` of `i`.
See more: fock-goncharov-cluster-ensembles, §2.1, Lemma 2.1. -/
def natTransOfSteps (s : LatticeSeed I Λ) (P : LatticeSeed I Λ → Prop)
    (hP : ∀ {s t : LatticeSeed I Λ}, s.ClusterStep t → (P t ↔ P s)) (hs : P s)
    (m : ∀ t : LatticeSeed I Λ, PositiveTorus.Birational.toPos.obj (aStep.obj t) ⟶
      PositiveTorus.Birational.toPos.obj (xStep.obj t))
    (hm : ∀ {s t : LatticeSeed I Λ} (e : s.ClusterStep t), P s →
      PositiveTorus.Birational.toPos.map (aStep.map e) ≫ m t =
        m s ≫ PositiveTorus.Birational.toPos.map (xStep.map e)) :
    (aPositiveSpace s).ψ ⋙ PositiveTorus.Birational.toPos ⟶
      𝟭 _ ⋙ (xPositiveSpace s).ψ ⋙ PositiveTorus.Birational.toPos where
  app t := m t.obj.as.as
  naturality j₁ j₂ f := by
    have key : ∀ {x y : ClusterModularGroupoid I Λ} (g : x ⟶ y), P x.as.as →
        PositiveTorus.Birational.toPos.map (aOnG.map g) ≫ m y.as.as =
          m x.as.as ≫ PositiveTorus.Birational.toPos.map (xOnG.map g) := by
      intro x y g hx
      induction g using Quot.inductionOn with
      | h g => exact square_of_freeHom P hP m hm g hx
    exact key ((ObjectProperty.ι _).map f) ((component_iff P hP s j₁).2 hs)

/-- The morphism `A_{|i|} → X_{|i|}` over `𝟭` with components `m_t`, from squares on steps.
See more: fock-goncharov-cluster-ensembles, §1.1, unnumbered (morphisms of positive spaces). -/
def homOfSteps (s : LatticeSeed I Λ) (P : LatticeSeed I Λ → Prop)
    (hP : ∀ {s t : LatticeSeed I Λ}, s.ClusterStep t → (P t ↔ P s)) (hs : P s)
    (m : ∀ t : LatticeSeed I Λ, PositiveTorus.Birational.toPos.obj (aStep.obj t) ⟶
      PositiveTorus.Birational.toPos.obj (xStep.obj t))
    (hm : ∀ {s t : LatticeSeed I Λ} (e : s.ClusterStep t), P s →
      PositiveTorus.Birational.toPos.map (aStep.map e) ≫ m t =
        m s ≫ PositiveTorus.Birational.toPos.map (xStep.map e)) :
    (aPositiveSpace s).Hom (xPositiveSpace s) where
  μ := 𝟭 _
  m := natTransOfSteps s P hP hs m hm

/-- `homOfSteps` lies over the identity of `G_{|i|}`.
See more: fock-goncharov-cluster-ensembles, Definition 1.10. The statement is for a property `P` of
seeds that is invariant under cluster steps and holds at `s`. -/
theorem homOfSteps_μ (s : LatticeSeed I Λ) (P : LatticeSeed I Λ → Prop)
    (hP : ∀ {s t : LatticeSeed I Λ}, s.ClusterStep t → (P t ↔ P s)) (hs : P s)
    (m : ∀ t : LatticeSeed I Λ, PositiveTorus.Birational.toPos.obj (aStep.obj t) ⟶
      PositiveTorus.Birational.toPos.obj (xStep.obj t))
    (hm : ∀ {s t : LatticeSeed I Λ} (e : s.ClusterStep t), P s →
      PositiveTorus.Birational.toPos.map (aStep.map e) ≫ m t =
        m s ≫ PositiveTorus.Birational.toPos.map (xStep.map e)) :
    (homOfSteps s P hP hs m hm).μ = 𝟭 _ :=
  rfl

/-- A character determines its weight: `X^v = X^w` forces `v = w`.
See more: fock-goncharov-cluster-ensembles, p. 5, unnumbered. -/
theorem _root_.AlgebraicGeometry.PositiveTorus.character_injective (H : PositiveTorus) :
    Function.Injective H.character := by
  intro v w h
  have h' := congrArg Subtype.val h
  change algebraMap (AddMonoidAlgebra ℚ H.Λ) _ (.single v 1) =
    algebraMap (AddMonoidAlgebra ℚ H.Λ) _ (.single w 1) at h'
  exact AddMonoidAlgebra.single_left_injective one_ne_zero (IsFractionRing.injective _ _ h')

/-- `Pos` sends the monomial isomorphism `i_E` to a map with `i_E^* X^v = X^{E v}`.
See more: fock-goncharov-cluster-ensembles, Definition 1.3. -/
theorem toPos_map_monomialIso_character {H₁ H₂ : PositiveTorus} (E : H₂.Λ ≃+ H₁.Λ) (v : H₂.Λ) :
    PositiveMap.pullback (PositiveTorus.Birational.toPos.map (X := H₁) (Y := H₂)
      (PositiveTorus.monomialIso E)) (H₂.character v) = H₁.character (E v) := by
  apply Subtype.ext
  change latticeTorus.monomialPullback E (algebraMap (AddMonoidAlgebra ℚ H₂.Λ) _ (.single v 1)) =
    algebraMap (AddMonoidAlgebra ℚ H₁.Λ) _ (.single (E v) 1)
  rw [latticeTorus.monomialPullback_algebraMap, AddMonoidAlgebra.domCongr_single]

/-- The lattice isomorphism `δ_t : Λ → Λ°_t`, `e_i ↦ f_i` of a seed.
See more: fock-goncharov-cluster-ensembles, §1.2, unnumbered, formula (4). -/
def basisMap (t : LatticeSeed I Λ) : Λ →+ t.quasidualLattice :=
  (t.basis.equiv t.quasidualBasis (Equiv.refl I)).toLinearMap.toAddMonoidHom

/-- `δ` is natural under seed isomorphisms: `ψ_e ∘ δ_t = δ_s ∘ χ_e`.
See more: fock-goncharov-cluster-ensembles, §1.2, unnumbered (seed isomorphisms). -/
theorem basisMap_iso {s t : LatticeSeed I Λ} (e : s.Iso t) (v : Λ) :
    t.quasidualBasis.equiv s.quasidualBasis e.σ.symm (basisMap t v) =
      basisMap s (t.basis.equiv s.basis e.σ.symm v) := by
  have h : (t.quasidualBasis.equiv s.quasidualBasis e.σ.symm).toLinearMap ∘ₗ
      (t.basis.equiv t.quasidualBasis (Equiv.refl I)).toLinearMap =
      (s.basis.equiv s.quasidualBasis (Equiv.refl I)).toLinearMap ∘ₗ
        (t.basis.equiv s.basis e.σ.symm).toLinearMap := t.basis.ext fun b => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, Module.Basis.equiv_apply, Module.Basis.equiv_apply,
      Module.Basis.equiv_apply, Module.Basis.equiv_apply, Equiv.refl_apply, Equiv.refl_apply]
  exact LinearMap.congr_fun h v

/-- At a seed isomorphism `e : s → t`, monomial components `m_{φ_s}`, `m_{φ_t}` give a square in
`Pos` when the lattice square `ψ_e ∘ φ_t = φ_s ∘ χ_e` commutes.
See more: fock-goncharov-cluster-ensembles, §2.1, Proposition 2.2 (isomorphism case). -/
theorem square_iso_monomial {s t : LatticeSeed I Λ} (e : s.Iso t)
    (φs : Λ →+ s.quasidualLattice) (φt : Λ →+ t.quasidualLattice)
    (h : ∀ v, t.quasidualBasis.equiv s.quasidualBasis e.σ.symm (φt v) =
      φs (t.basis.equiv s.basis e.σ.symm v)) :
    PositiveTorus.Birational.toPos.map (aStep.map (ClusterStep.iso e)) ≫
        (PositiveTorus.monomialMap (H₁ := t.aPositive) (H₂ := t.xPositive) φt) =
      (PositiveTorus.monomialMap (H₁ := s.aPositive) (H₂ := s.xPositive) φs) ≫
        PositiveTorus.Birational.toPos.map (xStep.map (ClusterStep.iso e)) := by
  refine PositiveMap.ext_character _ _ fun v => ?_
  have h1 := PositiveTorus.monomialMap_character (H₁ := t.aPositive) (H₂ := t.xPositive) φt v
  have h2 := toPos_map_monomialIso_character (H₁ := s.aPositive) (H₂ := t.aPositive)
    (t.quasidualBasis.equiv s.quasidualBasis e.σ.symm).toAddEquiv (φt v)
  have h3 := toPos_map_monomialIso_character (H₁ := s.xPositive) (H₂ := t.xPositive)
    (t.basis.equiv s.basis e.σ.symm).toAddEquiv v
  have h4 := PositiveTorus.monomialMap_character (H₁ := s.aPositive) (H₂ := s.xPositive) φs
    (t.basis.equiv s.basis e.σ.symm v)
  exact ((congrArg (PositiveMap.pullback (PositiveTorus.Birational.toPos.map
      (aStep.map (ClusterStep.iso e)))) h1).trans h2).trans
    ((congrArg s.aPositive.character (h v)).trans (h4.symm.trans
      (congrArg (PositiveMap.pullback (PositiveTorus.monomialMap (H₁ := s.aPositive)
        (H₂ := s.xPositive) φs)) h3.symm)))

/-- The property that every basis vector is frozen (`frozen = Set.univ`) is preserved by every
elementary seed transformation, in both directions.
See more: fock-goncharov-cluster-ensembles, §1.2, unnumbered. -/
theorem ClusterStep.frozen_eq_univ_iff {s t : LatticeSeed I Λ} (e : s.ClusterStep t) :
    t.frozen = Set.univ ↔ s.frozen = Set.univ := by
  cases e with
  | mutate k hk => exact Iff.rfl
  | iso e =>
    rw [Set.eq_univ_iff_forall, Set.eq_univ_iff_forall]
    refine ⟨fun h a => (e.frozen_iff a).1 (h _), fun h b => ?_⟩
    rw [← e.σ.apply_symm_apply b]
    exact (e.frozen_iff _).2 (h _)

/-- With every vector there is no mutation, so a family of lattice maps `φ_t : Λ → Λ°_t`
natural under seed isomorphisms gives a morphism `A_{|i|} → X_{|i|}` over `𝟭` with monomial
components `m_t = m_{φ_t}`.
See more: fock-goncharov-cluster-ensembles, §1.1, unnumbered (morphisms of positive spaces). -/
def homOfFrozen (s : LatticeSeed I Λ) (hs : s.frozen = Set.univ)
    (φ : ∀ t : LatticeSeed I Λ, Λ →+ t.quasidualLattice)
    (hφ : ∀ {s t : LatticeSeed I Λ} (e : s.Iso t) (v : Λ),
      t.quasidualBasis.equiv s.quasidualBasis e.σ.symm (φ t v) =
        φ s (t.basis.equiv s.basis e.σ.symm v)) :
    (aPositiveSpace s).Hom (xPositiveSpace s) :=
  homOfSteps s (fun t => t.frozen = Set.univ) ClusterStep.frozen_eq_univ_iff hs
    (fun t => PositiveTorus.monomialMap (H₁ := t.aPositive) (H₂ := t.xPositive) (φ t))
    (fun e ht => by
      cases e with
      | mutate k hk => exact absurd (by rw [ht]; exact Set.mem_univ k) hk
      | iso e => exact square_iso_monomial e _ _ (hφ e))

/-- The component of `homOfFrozen` at `t` pulls `X^v` back to `A^{φ_t v}`.
See more: fock-goncharov-cluster-ensembles, §1.1, unnumbered (morphisms of positive spaces). -/
theorem homOfFrozen_app (s : LatticeSeed I Λ) (hs : s.frozen = Set.univ)
    (φ : ∀ t : LatticeSeed I Λ, Λ →+ t.quasidualLattice)
    (hφ : ∀ {s t : LatticeSeed I Λ} (e : s.Iso t) (v : Λ),
      t.quasidualBasis.equiv s.quasidualBasis e.σ.symm (φ t v) =
        φ s (t.basis.equiv s.basis e.σ.symm v))
    (t : (aPositiveSpace s).G) (v : Λ) :
    PositiveMap.pullback ((homOfFrozen s hs φ hφ).m.app t)
        (((xPositiveSpace s).ψ.obj ((homOfFrozen s hs φ hφ).μ.obj t)).character v) =
      ((aPositiveSpace s).ψ.obj t).character (φ t.obj.as.as v) :=
  PositiveTorus.monomialMap_character (H₁ := t.obj.as.as.aPositive)
    (H₂ := t.obj.as.as.xPositive) (φ t.obj.as.as) v

/-- `homOfFrozen` is strict over `𝟭`.
See more: fock-goncharov-cluster-ensembles, §1.1, unnumbered (strict morphisms). -/
theorem homOfFrozen_isStrict (s : LatticeSeed I Λ) (hs : s.frozen = Set.univ)
    (φ : ∀ t : LatticeSeed I Λ, Λ →+ t.quasidualLattice)
    (hφ : ∀ {s t : LatticeSeed I Λ} (e : s.Iso t) (v : Λ),
      t.quasidualBasis.equiv s.quasidualBasis e.σ.symm (φ t v) =
        φ s (t.basis.equiv s.basis e.σ.symm v)) :
    (homOfFrozen s hs φ hφ).μ = 𝟭 _ ∧ (homOfFrozen s hs φ hφ).IsStrict :=
  ⟨rfl, fun t => ⟨φ t.obj.as.as, homOfFrozen_app s hs φ hφ t⟩⟩

/-- The pin holds for `homOfFrozen` if and only if `φ_t = p_t^*` at every seed of `G_{|i|}`.
See more: fock-goncharov-cluster-ensembles, §1.2, unnumbered, formula (11):
p : Ai → Xi , p∗ Xi = ∏_{j ∈ I} Aj^{εij}. -/
theorem isEnsembleMap_homOfFrozen_iff (s : LatticeSeed I Λ) (hs : s.frozen = Set.univ)
    (φ : ∀ t : LatticeSeed I Λ, Λ →+ t.quasidualLattice)
    (hφ : ∀ {s t : LatticeSeed I Λ} (e : s.Iso t) (v : Λ),
      t.quasidualBasis.equiv s.quasidualBasis e.σ.symm (φ t v) =
        φ s (t.basis.equiv s.basis e.σ.symm v)) :
    IsEnsembleMap (homOfFrozen s hs φ hφ) ↔
      ∀ (t : (aPositiveSpace s).G) (v : Λ), φ t.obj.as.as v = pLattice t.obj.as.as v := by
  refine ⟨fun h t v => ?_, fun h => ⟨rfl, fun t v => ?_⟩⟩
  · exact PositiveTorus.character_injective t.obj.as.as.aPositive
      ((homOfFrozen_app s hs φ hφ t v).symm.trans (h.2 t v))
  · rw [homOfFrozen_app, h t v]

/-- With every vector frozen, the pinned map: components `m_t = m_{p_t^*}`, `p_t^* = pLattice t`
(natural under seed isomorphisms by `pLattice_iso`). No hypothesis on `ε`: off the regime
`IntegralAll` it pins the floors `⌊ε_ij⌋`, not the exponents of the source.
See more: fock-goncharov-cluster-ensembles, §2.1, unnumbered, formula (24):
pi : Ai → Xi , p∗i Xi := ∏_{j ∈ I} Aj^{εij}. -/
def ensembleMapOfFrozen (s : LatticeSeed I Λ) (hs : s.frozen = Set.univ) :
    (aPositiveSpace s).Hom (xPositiveSpace s) :=
  homOfFrozen s hs (fun t => (pLattice t).toAddMonoidHom)
    (fun e v => (LinearMap.congr_fun (pLattice_iso e) v).symm)

/-- `ensembleMapOfFrozen` satisfies the pin.
See more: fock-goncharov-cluster-ensembles, §1.2, unnumbered, formula (11):
p : Ai → Xi , p∗ Xi = ∏_{j ∈ I} Aj^{εij}. -/
theorem isEnsembleMap_ensembleMapOfFrozen (s : LatticeSeed I Λ) (hs : s.frozen = Set.univ) :
    IsEnsembleMap (ensembleMapOfFrozen s hs) :=
  (isEnsembleMap_homOfFrozen_iff s hs (fun t => (pLattice t).toAddMonoidHom)
    (fun e v => (LinearMap.congr_fun (pLattice_iso e) v).symm)).2 fun _ _ => rfl

end ClusterEnsemble.LatticeSeed
