/-
Tests for the right modules over the little discs operad.
-/
import Canon.Published2.LittleDiscs.RightModule
import Mathlib.Analysis.Complex.Isometry

/-!
# Tests for the right modules over the little discs operad

* The little discs operad is a right module over itself, and for every `k` the embeddings of discs
  in `k` discs are the free right module on one family of `k` discs.
* With the discrete topology these embeddings are not a right module.
* In the right module of a manifold there is one family of no discs, discs can be forgotten, and a
  disc can be replaced by a smaller one with the same centre.  A point has no room for two discs of
  dimension 0.  Embeddings of manifolds act functorially.
* The rotations of the plane can serve as frames for the discs embedded in oriented surfaces.
-/

noncomputable section

namespace Published2.LittleDiscs.RightModuleSanity

universe u

open CategoryTheory Opposite Operad Metric
open Manifold (Orientation)
open scoped Manifold

section Free

variable {E G : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G]
  [TopologicalSpace G] {ρ : G →* (E ≃ₗᵢ[ℝ] E)}

omit [TopologicalSpace G] in
/-- The composite of two morphisms embeds the discs one after the other. -/
theorem whole_comp {l m n : Discs ρ} (c : l ⟶ m) (c' : m ⟶ n) (p : Fin l.card × ball (0 : E) 1) :
    (c ≫ c').1.whole ρ (c ≫ c').2 p = c'.1.whole ρ c'.2 (c.1.whole ρ c.2 p) :=
  Operation.whole_comp c'.2 c.2 p

variable [ContinuousMul G] (hρ : Continuous fun p : G × E => ρ p.1 p.2)

/-- The embeddings of discs in `k` discs form a right module.  For `k = 1` this is the little discs
operad as a right module over itself. -/
def discsInto (k : Discs ρ) : RightModule ρ where
  obj :=
    { obj m := .of (m.unop ⟶ k)
      map c := TopCat.ofHom ⟨fun d => c.unop ≫ d,
        (Operation.continuous_comp hρ).comp (continuous_id.prodMk continuous_const)⟩
      map_id _ := TopCat.ext fun d => Category.id_comp d
      map_comp c c' := TopCat.ext fun d => Category.assoc c'.unop c.unop d }
  property _ _ := (Operation.continuous_comp hρ).comp continuous_swap

/-- **The Yoneda lemma.**  The right module of the discs in `k` discs is free on one family of `k`
discs: a map to a right module `M` is given by a point of `M k`. -/
theorem existsUnique_hom (k : Discs ρ) (M : RightModule.{u} ρ) (x : M.obj.obj (op k)) :
    ∃! φ : discsInto hρ k ⟶ M, φ.hom.app (op k) (𝟙 k) = x := by
  refine ⟨ObjectProperty.homMk
    { app m := TopCat.ofHom ⟨fun c => M.obj.map c.op x, (M.property _ _).comp (.prodMk_left x)⟩
      naturality m m' c := TopCat.ext fun d => ?_ }, ?_, fun φ hφ => ?_⟩
  · exact ConcreteCategory.congr_hom (M.obj.map_comp d.op c) x
  · exact ConcreteCategory.congr_hom (M.obj.map_id (op k)) x
  · refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun m => TopCat.ext fun c => ?_))
    have h := ConcreteCategory.congr_hom (φ.hom.naturality (Quiver.Hom.op (X := m.unop) c)) (𝟙 k)
    refine (congrArg (φ.hom.app m) (Category.comp_id (X := m.unop) c).symm).trans (h.trans ?_)
    exact congrArg (M.obj.map _) hφ

end Free

section Discrete

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E] [Group G]
  [TopologicalSpace G] {ρ : G →* (E ≃ₗᵢ[ℝ] E)}

/-- The concentric disc of radius `r` in each of `n` unit discs. -/
def shrink (n : ℕ) (r : Set.Ioc (0 : ℝ) 1) : (⟨n⟩ : Discs ρ) ⟶ ⟨n⟩ :=
  ⟨⟨fun i => some (i, ⟨r, 0, r.2.1, by simpa using r.2.2, fun h => (not_subsingleton E h).elim⟩, 1),
    fun i j t d d' hij h h' => (hij ((congrArg Prod.fst (Option.some.inj h)).trans
      (congrArg Prod.fst (Option.some.inj h')).symm)).elim⟩, fun _ => rfl⟩

theorem continuous_shrink (n : ℕ) : Continuous (shrink n : _ → ((⟨n⟩ : Discs ρ) ⟶ ⟨n⟩)) := by
  refine Operation.continuous_iff_slot.2 fun i => continuous_sigmaMk.comp
    (.prodMk (continuous_induced_rng.2 ?_) continuous_const)
  exact continuous_subtype_val.prodMk continuous_const

/-- With the discrete topology the embeddings of discs in one disc are not a right module. -/
theorem not_exists_discrete :
    ¬ ∃ M : RightModule ρ, M.obj = yoneda.obj (⟨1⟩ : Discs ρ) ⋙ TopCat.discrete := by
  rintro ⟨⟨_, h⟩, rfl⟩
  have hc : Continuous fun r =>
      (yoneda.obj (⟨1⟩ : Discs ρ) ⋙ TopCat.discrete).map (shrink 1 r : (⟨1⟩ : Discs ρ) ⟶ ⟨1⟩).op
        (𝟙 (⟨1⟩ : Discs ρ)) :=
    (h ⟨1⟩ ⟨1⟩).comp ((continuous_shrink 1).prodMk continuous_const)
  have : PreconnectedSpace (Set.Ioc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioc
  have : DiscreteTopology ((yoneda.obj (⟨1⟩ : Discs ρ) ⋙ TopCat.discrete).obj (op ⟨1⟩)) := ⟨rfl⟩
  have h1 := PreconnectedSpace.constant inferInstance hc (x := ⟨1, one_pos, le_rfl⟩)
    (y := ⟨1 / 2, by norm_num, by norm_num⟩)
  have key (c : (⟨1⟩ : Discs ρ) ⟶ ⟨1⟩) :
      (yoneda.obj (⟨1⟩ : Discs ρ) ⋙ TopCat.discrete).map c.op (𝟙 (⟨1⟩ : Discs ρ)) = c :=
    Category.comp_id c
  have h2 := congrArg (fun c : (⟨1⟩ : Discs ρ) ⟶ ⟨1⟩ => ((c.1.slot 0).get (c.2 0)).2.1.radius)
    ((key _).symm.trans (h1.trans (key _)))
  norm_num [shrink] at h2

end Discrete

section Manifolds

variable {n : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
  {ρ : G →* (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))}
  {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H'}
  {I'' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H''}
  {L N M : Type u} [TopologicalSpace L] [ChartedSpace H'' L] [IsManifold I'' 1 L]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' 1 N]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {oL : Orientation I'' L} {oN : Orientation I' N} {oM : Orientation I M}
  (hρ : Continuous fun p : G × EuclideanSpace ℝ (Fin n) => ρ p.1 p.2)
  (hdet : ∀ g, 0 < LinearMap.det (ρ g).toLinearEquiv.toLinearMap)

/-- The families of `k` discs in an oriented manifold. -/
abbrev Family (oM : Orientation I M) (k : ℕ) : Type u :=
  EmbeddingSpace (Fin k) ((Orientation.euclidean n).restrictOpens (unitBall n)) oM

/-- There is one family of no discs in a manifold. -/
theorem nonempty_unique_zero :
    Nonempty (Unique ((RightModule.embeddings hρ hdet oM).obj.obj (op ⟨0⟩))) :=
  ⟨⟨⟨⟨⟨fun p => p.1.elim0, continuous_of_const fun p => p.1.elim0⟩, .of_isEmpty _,
    fun i => i.elim0⟩⟩, fun _ => Subtype.ext (ContinuousMap.ext fun p => p.1.elim0)⟩⟩

/-- The embedding of full discs given by an injection. -/
def full {k l : ℕ} (ι : Fin k ↪ Fin l) : (⟨k⟩ : Discs ρ) ⟶ ⟨l⟩ :=
  ⟨⟨fun i => some (ι i, ⟨1, 0, one_pos, by simp, fun _ => rfl⟩, 1), fun i j t d d' hij h h' =>
    (hij (ι.injective ((congrArg Prod.fst (Option.some.inj h)).trans
      (congrArg Prod.fst (Option.some.inj h')).symm))).elim⟩, fun _ => rfl⟩

/-- Discs are forgotten by embedding the others in themselves. -/
theorem map_full {k l : ℕ} (ι : Fin k ↪ Fin l) (e : Family oM l) :
    (RightModule.embeddings hρ hdet oM).obj.map (X := op ⟨l⟩) (Y := op ⟨k⟩) (full ι).op e =
      EmbeddingSpace.select ι e := by
  refine Subtype.ext (ContinuousMap.ext fun p => congrArg e.1 ?_)
  refine (Operation.whole_eq (full (ρ := ρ) ι).2 (s := p.1) rfl p.2).trans
    (Prod.ext rfl (Subtype.ext ?_))
  simp only [map_one, LinearIsometryEquiv.coe_one, id_eq, one_smul, add_zero]
  rfl

/-- A disc is replaced by the smaller disc of radius `r` with the same centre. -/
theorem map_shrink [Nontrivial (EuclideanSpace ℝ (Fin n))] {k : ℕ} (r : Set.Ioc (0 : ℝ) 1)
    (e e' : Family oM k)
    (he : (RightModule.embeddings hρ hdet oM).obj.map (X := op ⟨k⟩) (Y := op ⟨k⟩)
      (shrink k r).op e = e') (i : Fin k) {v w : unitBall n}
    (hw : (w : EuclideanSpace ℝ (Fin n)) = (r : ℝ) • (v : EuclideanSpace ℝ (Fin n))) :
    e'.1 (i, v) = e.1 (i, w) := by
  subst he
  refine congrArg e.1 ((Operation.whole_eq (shrink (ρ := ρ) k r).2 (s := i) rfl v).trans
    (Prod.ext rfl (Subtype.ext ?_)))
  simp [hw]

/-- A disc that fills the disc `i` with the frame `γ` is turned in its place by `γ`. -/
theorem map_turn {k : ℕ} {c : Operation (EuclideanSpace ℝ (Fin n)) G (Fin k) (Fin k)}
    (h : ∀ i, (c.slot i).isSome) (e e' : Family oM k)
    (he : (RightModule.embeddings hρ hdet oM).obj.map (X := op ⟨k⟩) (Y := op ⟨k⟩)
      (Quiver.Hom.op (X := (⟨k⟩ : Discs ρ)) (Y := ⟨k⟩) ⟨c, h⟩) e = e') {i : Fin k} {γ : G}
    (hi : c.slot i = some (i, ⟨1, 0, one_pos, by simp, fun _ => rfl⟩, γ))
    {v w : unitBall n} (hw : (w : EuclideanSpace ℝ (Fin n)) = ρ γ v) :
    e'.1 (i, v) = e.1 (i, w) := by
  subst he
  refine congrArg e.1 ((Operation.whole_eq h hi v).trans (Prod.ext rfl (Subtype.ext ?_)))
  simp [hw]

/-- The discs of a family are embedded, without overlap. -/
theorem injective_family {k : Discs ρ} (e : (RightModule.embeddings hρ hdet oM).obj.obj (op k)) :
    Function.Injective e.1 :=
  e.2.1.injective

/-- A point has no room for two discs of dimension 0. -/
theorem isEmpty_family_point {G : Type*} [Group G] [TopologicalSpace G]
    {ρ : G →* (EuclideanSpace ℝ (Fin 0) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 0))}
    (hρ : Continuous fun p : G × EuclideanSpace ℝ (Fin 0) => ρ p.1 p.2)
    (hdet : ∀ g, 0 < LinearMap.det (ρ g).toLinearEquiv.toLinearMap) :
    IsEmpty ((RightModule.embeddings hρ hdet (Orientation.euclidean 0)).obj.obj (op ⟨2⟩)) :=
  ⟨fun e => zero_ne_one (α := Fin 2) <| congrArg Prod.fst <| injective_family hρ hdet e
    (a₁ := (0, ⟨0, by simp⟩)) (a₂ := (1, ⟨0, by simp⟩)) (Subsingleton.elim _ _)⟩

/-- The identity of a manifold induces the identity of its right module. -/
theorem pushforward_id (g : EmbeddingSpace Unit oM oM) (hg : ∀ x, g.1 ((), x) = x) :
    RightModule.pushforward hρ hdet g = 𝟙 _ :=
  ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ => TopCat.ext fun _ =>
    Subtype.ext (ContinuousMap.ext fun _ => hg _)))

/-- The composite of embeddings of manifolds induces the composite of the maps of right modules. -/
theorem pushforward_comp (f : EmbeddingSpace Unit oL oN) (g : EmbeddingSpace Unit oN oM)
    (h : EmbeddingSpace Unit oL oM) (hh : ∀ x, h.1 ((), x) = g.1 ((), f.1 ((), x))) :
    RightModule.pushforward hρ hdet h =
      RightModule.pushforward hρ hdet f ≫ RightModule.pushforward hρ hdet g :=
  ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ => TopCat.ext fun _ =>
    Subtype.ext (ContinuousMap.ext fun _ => hh _)))

end Manifolds

section Plane

/-- The rotations of the plane. -/
def planeRotation : Circle →* (EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) where
  toFun a := (Complex.orthonormalBasisOneI.repr.symm.trans (rotation a)).trans
    Complex.orthonormalBasisOneI.repr
  map_one' := by ext; simp
  map_mul' a b := by ext; simp

theorem continuous_planeRotation :
    Continuous fun p : Circle × EuclideanSpace ℝ (Fin 2) => planeRotation p.1 p.2 :=
  Complex.orthonormalBasisOneI.repr.continuous.comp (continuous_fst.smul
    (Complex.orthonormalBasisOneI.repr.symm.continuous.comp continuous_snd))

theorem det_planeRotation_pos (a : Circle) :
    0 < LinearMap.det (planeRotation a).toLinearEquiv.toLinearMap := by
  have h := LinearMap.det_conj (rotation a).toLinearEquiv.toLinearMap
    Complex.orthonormalBasisOneI.repr.toLinearEquiv
  rw [det_rotation] at h
  exact h.symm ▸ one_pos

end Plane

end Published2.LittleDiscs.RightModuleSanity

end
