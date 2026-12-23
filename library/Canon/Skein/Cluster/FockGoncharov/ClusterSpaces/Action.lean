import Canon.Skein.Cluster.FockGoncharov.ClusterSpaces.Uniqueness
import Canon.Skein.Cluster.FockGoncharov.ClusterSpaces.TransitionDomain
import Canon.Skein.Cluster.FockGoncharov.ClusterSpaces.Gluing
import Canon.Skein.Cluster.FockGoncharov.ClusterSpaces.Pentagon

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.PositiveSpace.GluedScheme

open GluedComparison

variable {X : PositiveSpace.{0}} {α₀ α₁ : X.G}

/-- Re-indexing by `g` does not change the transitions: `(f_d g⁻¹)(f_c g⁻¹)⁻¹ = f_d f_c⁻¹`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem comp_inv_comp_inv {α β : X.G} (f₁ : α ⟶ α₁) (f₂ : β ⟶ α₁) (g : α₀ ⟶ α₁) :
    (f₂ ≫ Groupoid.inv g) ≫ Groupoid.inv (f₁ ≫ Groupoid.inv g) = f₂ ≫ Groupoid.inv f₁ := by
  simp [Groupoid.inv_eq_inv]

/-- A gluing `G` at `α₀` read at `α₁` along `g : α₀ ⟶ α₁`: the same scheme `X*`, the chart of
`(α, f : α ⟶ α₁)` being the chart of `(α, f ≫ g⁻¹)` of `G`. The print glues `X*` from the tori
without a base object; the base object only indexes the charts.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
def rebase (G : X.GluedScheme α₀) (g : α₀ ⟶ α₁) : X.GluedScheme α₁ where
  toScheme := G.toScheme
  chart c := G.chart ⟨c.1, c.2 ≫ Groupoid.inv g⟩
  iSup_opensRange := by
    rw [eq_top_iff, ← G.iSup_opensRange]
    refine iSup_le fun c => ?_
    have key : ∀ {c d : Σ α : X.G, α ⟶ α₀}, c = d →
        (G.chart c).opensRange = (G.chart d).opensRange := by
      rintro c _ rfl
      rfl
    obtain ⟨α, f⟩ := c
    have e : (⟨α, f⟩ : Σ α : X.G, α ⟶ α₀) = ⟨α, (f ≫ g) ≫ Groupoid.inv g⟩ := by
      simp [Groupoid.inv_eq_inv]
    exact le_iSup_of_le ⟨α, f ≫ g⟩ (key e).le
  pullback_chart c d F := by
    simpa only [comp_inv_comp_inv] using
      G.pullback_chart ⟨c.1, c.2 ≫ Groupoid.inv g⟩ ⟨d.1, d.2 ≫ Groupoid.inv g⟩ F
  maximal c d U _ φ _ h :=
    G.maximal ⟨c.1, c.2 ≫ Groupoid.inv g⟩ ⟨d.1, d.2 ≫ Groupoid.inv g⟩ U φ
      (by simpa only [comp_inv_comp_inv] using h)

/-- The chart of `(α, f)` of the re-indexed gluing is the chart of `(α, f ≫ g⁻¹)` of `G`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem rebase_chart (G : X.GluedScheme α₀) (g : α₀ ⟶ α₁) (c : Σ α : X.G, α ⟶ α₁) :
    (G.rebase g).chart c = G.chart ⟨c.1, c.2 ≫ Groupoid.inv g⟩ :=
  rfl

/-- The action of a loop `g : α₀ ⟶ α₀` of the coordinate groupoid on `X*`: the unique
chart-compatible isomorphism from the gluing re-indexed by `g` to `G`. On points with values in
a semifield the print states the action of the fundamental group; on `X*` it is this one.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
def action (G : X.GluedScheme α₀) (g : α₀ ⟶ α₀) : G.toScheme ≅ G.toScheme :=
  (G.rebase g).iso G

/-- The action of `g` carries the chart of `(α, f)` to the chart of `(α, f ≫ g)`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
@[reassoc]
theorem chart_action (G : X.GluedScheme α₀) (g : α₀ ⟶ α₀) (c : Σ α : X.G, α ⟶ α₀) :
    G.chart c ≫ (G.action g).hom = G.chart ⟨c.1, c.2 ≫ g⟩ := by
  obtain ⟨α, f⟩ := c
  have e : (f ≫ g) ≫ Groupoid.inv g = f := by
    simp [Groupoid.inv_eq_inv]
  have h : G.chart ⟨α, (f ≫ g) ≫ Groupoid.inv g⟩ = G.chart ⟨α, f⟩ := by
    rw [e]
  rw [← h]
  exact (G.rebase g).chart_iso_hom G ⟨α, f ≫ g⟩

/-- The action of `g` is the only endomorphism of `X*` carrying the chart of each `(α, f)` to the
chart of `(α, f ≫ g)`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem eq_action_hom (G : X.GluedScheme α₀) (g : α₀ ⟶ α₀) (h : G.toScheme ⟶ G.toScheme)
    (hc : ∀ c : Σ α : X.G, α ⟶ α₀, G.chart c ≫ h = G.chart ⟨c.1, c.2 ≫ g⟩) :
    h = (G.action g).hom :=
  G.hom_ext fun c => (hc c).trans (G.chart_action g c).symm

/-- The identity loop acts as the identity.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem action_id (G : X.GluedScheme α₀) : G.action (𝟙 α₀) = Iso.refl _ :=
  Iso.ext (G.hom_ext fun c => by
    obtain ⟨α, f⟩ := c
    rw [chart_action, Iso.refl_hom, Category.comp_id]
    dsimp only
    rw [Category.comp_id])

/-- The action is functorial: `g ≫ g'` acts as the action of `g`, then that of `g'`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem action_comp (G : X.GluedScheme α₀) (g g' : α₀ ⟶ α₀) :
    (G.action (g ≫ g')).hom = (G.action g).hom ≫ (G.action g').hom :=
  G.hom_ext fun c => by
    rw [chart_action, chart_action_assoc, chart_action, Category.assoc]

/-- Functoriality for three loops: `g₁ ≫ g₂ ≫ g₃` acts as the three actions in turn.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem action_comp₃ (G : X.GluedScheme α₀) (g₁ g₂ g₃ : α₀ ⟶ α₀) :
    (G.action (g₁ ≫ g₂ ≫ g₃)).hom =
      (G.action g₁).hom ≫ (G.action g₂).hom ≫ (G.action g₃).hom := by
  rw [action_comp, action_comp]

/-- Functoriality for four loops.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem action_comp₄ (G : X.GluedScheme α₀) (g₁ g₂ g₃ g₄ : α₀ ⟶ α₀) :
    (G.action (g₁ ≫ g₂ ≫ g₃ ≫ g₄)).hom =
      (G.action g₁).hom ≫ (G.action g₂).hom ≫ (G.action g₃).hom ≫ (G.action g₄).hom := by
  rw [action_comp, action_comp₃]

/-- Functoriality for five loops.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem action_comp₅ (G : X.GluedScheme α₀) (g₁ g₂ g₃ g₄ g₅ : α₀ ⟶ α₀) :
    (G.action (g₁ ≫ g₂ ≫ g₃ ≫ g₄ ≫ g₅)).hom = (G.action g₁).hom ≫ (G.action g₂).hom ≫
      (G.action g₃).hom ≫ (G.action g₄).hom ≫ (G.action g₅).hom := by
  rw [action_comp, action_comp₄]

/-- If the charts of `(α₀, g)` and `(α₀, 𝟙)` of a gluing agree, then `ψ_g` is the identity: it
fixes every function pulled back by that chart, that is every rational function on `H_{α₀}`.
So the charts of `(α₀, g)` for loops `g` with `ψ_g ≠ 𝟙` are distinct embeddings of `H_{α₀}`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem map_eq_id_of_chart_eq (G : X.GluedScheme α₀) (g : α₀ ⟶ α₀)
    (hc : G.chart ⟨α₀, g⟩ = G.chart ⟨α₀, 𝟙 α₀⟩) : X.ψ.map g = 𝟙 _ := by
  refine PositiveBirationalIso.ext (RingEquiv.ext fun z => ?_)
  obtain ⟨F, rfl⟩ := (latticeTorus.functionFieldEquiv _).surjective z
  obtain ⟨F', rfl⟩ := functionFieldPullback_surjective (G.chart ⟨α₀, 𝟙 α₀⟩) F
  have hp := G.pullback_chart ⟨α₀, 𝟙 α₀⟩ ⟨α₀, g⟩ F'
  rw [MonomialGluing.functionFieldPullback_congr_apply hc] at hp
  simp only [Groupoid.inv_eq_inv, IsIso.inv_id, Category.comp_id] at hp
  exact hp.symm

/-- If a loop `g` acts on `X*` as the identity, then `ψ_g` is the identity: the charts of
`(α₀, 𝟙)` and `(α₀, g)` then agree.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem map_eq_id_of_action_hom_eq_id (G : X.GluedScheme α₀) (g : α₀ ⟶ α₀)
    (h : (G.action g).hom = 𝟙 _) : X.ψ.map g = 𝟙 _ := by
  refine G.map_eq_id_of_chart_eq g ?_
  have := G.chart_action g ⟨α₀, 𝟙 α₀⟩
  rw [h, Category.comp_id] at this
  dsimp only at this
  rw [Category.id_comp] at this
  exact this.symm

/-- If `ψ_g` is the identity, the loop `g` acts on `X*` as the identity: the `maximal` clause of
`G`, applied to the whole torus and its identity, glues the charts of `(α, f)` and `(α, f ≫ g)`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem action_hom_eq_id_of_map_eq_id (G : X.GluedScheme α₀) (g : α₀ ⟶ α₀)
    (h : X.ψ.map g = 𝟙 _) : (G.action g).hom = 𝟙 _ := by
  refine G.hom_ext fun c => ?_
  rw [chart_action, Category.comp_id]
  have hmap : X.ψ.map ((c.2 ≫ g) ≫ Groupoid.inv c.2) = 𝟙 _ := by
    rw [Functor.map_comp, Functor.map_comp, h, Category.comp_id, ← Functor.map_comp]
    simp [Groupoid.inv_eq_inv]
  have hmax := G.maximal c ⟨c.1, c.2 ≫ g⟩ ⊤ (⊤ : (torusScheme ℤ (X.ψ.obj c.1).Λ).Opens).ι
    (fun F => by
      dsimp only
      rw [hmap]
      exact congrArg _ ((latticeTorus.functionFieldEquiv _).symm_apply_apply F).symm)
  have := congrArg (fun k => (torusScheme ℤ (X.ψ.obj c.1).Λ).topIso.inv ≫ k) hmax
  simpa only [← Category.assoc, Scheme.toIso_inv_ι, Category.id_comp] using this

/-- A loop acts on `X*` as the identity exactly when `ψ` sends it to the identity.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem action_hom_eq_id_iff (G : X.GluedScheme α₀) (g : α₀ ⟶ α₀) :
    (G.action g).hom = 𝟙 _ ↔ X.ψ.map g = 𝟙 _ :=
  ⟨G.map_eq_id_of_action_hom_eq_id g, G.action_hom_eq_id_of_map_eq_id g⟩

end AlgebraicGeometry.PositiveSpace.GluedScheme

namespace ClusterEnsemble.A2Pentagon

open AlgebraicGeometry.PositiveSpace LatticeSeed

/-- On the `A₂` seed the class `stepHom` of `σ₁₀ ∘ μ₁` acts on every gluing `X*` of `X_{|i|}`
with exact order five: its first four powers act non-trivially, its fifth power trivially.

See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.5,
Corollary 2.18, pdf p. 24 (the element acting with order five on the X-side).
Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem xAction_stepHom_order_five (G : (xPositiveSpace lattice).GluedScheme base) :
    (G.action stepHom).hom ≠ 𝟙 _ ∧
      (G.action stepHom).hom ≫ (G.action stepHom).hom ≠ 𝟙 _ ∧
      (G.action stepHom).hom ≫ (G.action stepHom).hom ≫ (G.action stepHom).hom ≠ 𝟙 _ ∧
      (G.action stepHom).hom ≫ (G.action stepHom).hom ≫ (G.action stepHom).hom ≫
        (G.action stepHom).hom ≠ 𝟙 _ ∧
      (G.action stepHom).hom ≫ (G.action stepHom).hom ≫ (G.action stepHom).hom ≫
        (G.action stepHom).hom ≫ (G.action stepHom).hom = 𝟙 _ := by
  refine ⟨fun h => xPositiveSpace_map_stepHom_ne_id (G.map_eq_id_of_action_hom_eq_id _ h),
    fun h => xPositiveSpace_map_stepHom_pow_two_ne_id (G.map_eq_id_of_action_hom_eq_id _ ?_),
    fun h => xPositiveSpace_map_stepHom_pow_three_ne_id (G.map_eq_id_of_action_hom_eq_id _ ?_),
    fun h => xPositiveSpace_map_stepHom_pow_four_ne_id (G.map_eq_id_of_action_hom_eq_id _ ?_),
    ?_⟩
  · exact (G.action_comp _ _).trans h
  · exact (G.action_comp₃ _ _ _).trans h
  · exact (G.action_comp₄ _ _ _ _).trans h
  · exact (G.action_comp₅ _ _ _ _ _).symm.trans
      ((congrArg (fun k => (G.action k).hom) stepHom_pow_five).trans
        (congrArg Iso.hom G.action_id))

/-- On the `A₂` seed the class `stepHom` acts on every gluing `A*` of `A_{|i|}` non-trivially,
with fifth power the identity.

See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.2,
Proposition 1.8, pdf p. 9 (the period-five behaviour on the A-side).
Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem aAction_stepHom (G : (aPositiveSpace lattice).GluedScheme base) :
    (G.action stepHom).hom ≠ 𝟙 _ ∧
      (G.action stepHom).hom ≫ (G.action stepHom).hom ≫ (G.action stepHom).hom ≫
        (G.action stepHom).hom ≫ (G.action stepHom).hom = 𝟙 _ := by
  refine ⟨fun h => aPositiveSpace_map_stepHom_ne_id (G.map_eq_id_of_action_hom_eq_id _ h), ?_⟩
  exact (G.action_comp₅ _ _ _ _ _).symm.trans
    ((congrArg (fun k => (G.action k).hom) stepHom_pow_five).trans
      (congrArg Iso.hom G.action_id))

end ClusterEnsemble.A2Pentagon

namespace ClusterEnsemble.LatticeSeed

open AlgebraicGeometry.PositiveSpace

variable {I Λ : Type} [Fintype I] [DecidableEq I] [AddCommGroup Λ]

/-- The cluster A-scheme `A*` of the seed `s` as a term of `(aPositiveSpace s).GluedScheme _`:
the gluing of `A_{|i|}` at the object of `s`, given a gluing of every positive space (`glue`).
The hypothesis `glue` (the tori of an arbitrary positive space glued) is not built in this file.
With it the term is a gluing over ℤ, unique up to unique chart-compatible isomorphism
(`aClusterSchemeOf_existsUnique`); its relation to the source's scheme over ℚ is undecided
(this differs from the source). It is a scheme over `ℤ` (charts `Spec ℤ[Λ°_t]`, transitions
read on `ℚ(Λ°_t)`), a prescheme in the source's words, possibly not separated. It is not
a feed's cluster A-variety (the affine closure, p. 4).
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.2, pdf p. 10
(the cluster A-scheme as the tori glued along the transition maps).

Catalogue: qt-con-cluster-a-and-x-varieties. -/
def aClusterSchemeOf (glue : ∀ (X : PositiveSpace.{0}) (α₀ : X.G), X.GluedScheme α₀)
    (s : LatticeSeed I Λ) : (aPositiveSpace s).GluedScheme ⟨⟨⟨s⟩⟩, rfl⟩ :=
  glue (aPositiveSpace s) ⟨⟨⟨s⟩⟩, rfl⟩

/-- The cluster X-scheme `X*` of the seed `s` as a term of `(xPositiveSpace s).GluedScheme _`,
given a gluing of every positive space (`glue`), as for `aClusterSchemeOf`. A scheme
over `ℤ`, possibly not separated; not a feed's cluster X-variety (the affine closure, p. 4).
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.2, pdf p. 10
(the cluster X-scheme as the tori glued along the transition maps).

Catalogue: qt-con-cluster-a-and-x-varieties. -/
def xClusterSchemeOf (glue : ∀ (X : PositiveSpace.{0}) (α₀ : X.G), X.GluedScheme α₀)
    (s : LatticeSeed I Λ) : (xPositiveSpace s).GluedScheme ⟨⟨⟨s⟩⟩, rfl⟩ :=
  glue (xPositiveSpace s) ⟨⟨⟨s⟩⟩, rfl⟩

/-- ⸤The⸥ cluster A-scheme: every term of `(aPositiveSpace s).GluedScheme _` receives exactly one
chart-compatible morphism from `aClusterSchemeOf glue s` (an isomorphism); under the hypothesis `glue`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.2, pdf p. 10.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem aClusterSchemeOf_existsUnique
    (glue : ∀ (X : PositiveSpace.{0}) (α₀ : X.G), X.GluedScheme α₀) (s : LatticeSeed I Λ)
    (G : (aPositiveSpace s).GluedScheme ⟨⟨⟨s⟩⟩, rfl⟩) :
    ∃! h : GluedScheme.toScheme (aClusterSchemeOf glue s) ⟶ G.toScheme,
      ∀ c, GluedScheme.chart (aClusterSchemeOf glue s) c ≫ h = G.chart c :=
  ⟨(GluedScheme.iso (aClusterSchemeOf glue s) G).hom,
    GluedScheme.chart_iso_hom (aClusterSchemeOf glue s) G,
    fun h hc => GluedScheme.eq_iso_hom (aClusterSchemeOf glue s) G h hc⟩

/-- ⸤The⸥ cluster X-scheme: every term of `(xPositiveSpace s).GluedScheme _` receives exactly one
chart-compatible morphism from `xClusterSchemeOf glue s` (an isomorphism); under the hypothesis `glue`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.2, pdf p. 10.

Catalogue: qt-con-cluster-a-and-x-varieties. -/
theorem xClusterSchemeOf_existsUnique
    (glue : ∀ (X : PositiveSpace.{0}) (α₀ : X.G), X.GluedScheme α₀) (s : LatticeSeed I Λ)
    (G : (xPositiveSpace s).GluedScheme ⟨⟨⟨s⟩⟩, rfl⟩) :
    ∃! h : GluedScheme.toScheme (xClusterSchemeOf glue s) ⟶ G.toScheme,
      ∀ c, GluedScheme.chart (xClusterSchemeOf glue s) c ≫ h = G.chart c :=
  ⟨(GluedScheme.iso (xClusterSchemeOf glue s) G).hom,
    GluedScheme.chart_iso_hom (xClusterSchemeOf glue s) G,
    fun h hc => GluedScheme.eq_iso_hom (xClusterSchemeOf glue s) G h hc⟩

end ClusterEnsemble.LatticeSeed
