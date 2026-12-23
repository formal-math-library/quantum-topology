/-
Tests of fillings of X-cobordisms and their state sums.
-/
import Canon.DefectTQFT.HQFT.StateSumTheory.Sanity
import Canon.Lemmas.Links3.HQFT.FillingPaths
import Canon.Lemmas.Links3.HQFT.LoopedThreeSphere
import Canon.Lemmas.Links3.HQFT.NeutralLine
import Canon.Published3.HQFT.Filling
import Canon.Published3.HQFT.Trivialization.Sanity

/-!
# Fillings of X-cobordisms, tested

* The characteristic system of a filling extends those of the two ends.
* Over a path connected space the triangulations of fillings are those of class `C¹` that extend
  those of the ends.  The cylinder over a trivialized surface has one.
* The 3-sphere, as the boundary of the 4-simplex with any loops at the vertices, is a filling.  For
  every graded spherical fusion category its state sum is the inverse of the dimension of the
  component of degree one.
* For the lines of a finite group all entries of state sums are units.
* If there is no simple object in the degree of an edge the state sum is zero.
* The state sum theories are computed by these state sums.
-/

namespace Published3.XFillingSanity

universe u v w w' v₁ u₁

open CategoryTheory MonoidalCategory TensorCat DefectTQFT LoopedSphere Winding
open scoped Manifold

variable {X : Type v} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G}

section Filling

variable {W : HQFT.XCobordism.{u} X x 2} {τ₀ : XTrivialization W.xBase₀}
  {τ₁ : XTrivialization W.xBase₁}

/-- Property. The characteristic system of a filling consists of labels in the sense of the state
sum theories, for paths that extend any given ones for the trivializations of the two ends. -/
theorem exists_hasLabelling (F : XFilling W τ₀ τ₁)
    {δ₀ : ∀ v, Path (W.xBase₀.charMap (τ₀.T.vertex v)) x}
    {δ₁ : ∀ v, Path (W.xBase₁.charMap (τ₁.T.vertex v)) x}
    (hb₀ : ∀ v, τ₀.T.vertex v ∈ W.xBase₀.basepoints → ∀ t, δ₀ v t = x)
    (hb₁ : ∀ v, τ₁.T.vertex v ∈ W.xBase₁.basepoints → ∀ t, δ₁ v t = x)
    (h₀ : edgeLabel (φ : FundamentalGroup.Concat X x →* G) τ₀.T W.xBase₀.charMap δ₀ =
      τ₀.holonomy φ)
    (h₁ : edgeLabel (φ : FundamentalGroup.Concat X x →* G) τ₁.T W.xBase₁.charMap δ₁ =
      τ₁.holonomy φ) :
    ∃ δ : ∀ v, Path (W.charMap (F.T.vertex v)) x,
      edgeLabel (φ : FundamentalGroup.Concat X x →* G) F.T W.charMap δ =
          (fun e => φ (F.system e)) ∧
        PathsExtend F.ι₀ δ₀ δ ∧ PathsExtend F.ι₁ δ₁ δ := by
  obtain ⟨δ, h, hδ⟩ := F.exists_paths hb₀ hb₁ (funext fun e => φ.injective (congrFun h₀ e :))
    (funext fun e => φ.injective (congrFun h₁ e :))
  exact ⟨δ, funext fun e => (congrArg φ (congrFun h e) :), hδ⟩

/-- A homotopy takes a path to the one conjugate to it by the paths of the ends. -/
private theorem homotopic_evalAt {M : Type*} [TopologicalSpace M] {f g : C(M, X)}
    (H : f.Homotopy g) {a b : M} (p : Path a b) (ha : x = g a) (hb : x = g b) {q : Path x x}
    (hq : ∀ t, q t = g (p t)) :
    (((H.evalAt a).cast rfl ha).symm.trans
      ((p.map f.continuous).trans ((H.evalAt b).cast rfl hb))).Homotopic q := by
  let l : Path (0 : unitInterval) 1 := ⟨ContinuousMap.id _, rfl, rfl⟩
  have hI : (l.symm.trans ((Path.refl 0).trans l)).Homotopic (Path.refl 1) :=
    (Path.Homotopic.hcomp (Path.Homotopic.refl l.symm) ⟨Path.Homotopy.reflTrans l⟩).trans
      ⟨(Path.Homotopy.reflSymmTrans l).symm⟩
  have hM : ((Path.refl a).trans (p.trans (Path.refl b))).Homotopic p :=
    ⟨(Path.Homotopy.reflTrans _).trans (Path.Homotopy.transRefl p)⟩
  have h0 (t : unitInterval) : H ((l.symm.trans ((Path.refl 0).trans l)) t,
      ((Path.refl a).trans (p.trans (Path.refl b))) t) =
        (((H.evalAt a).cast rfl ha).symm.trans
          ((p.map f.continuous).trans ((H.evalAt b).cast rfl hb))) t := by
    simp only [Path.trans_apply]
    split_ifs <;> first | rfl | exact H.apply_zero _
  obtain ⟨K⟩ := hI
  obtain ⟨L⟩ := hM
  refine ⟨⟨⟨⟨fun z => H (K z, L z), H.continuous.comp (K.continuous.prodMk L.continuous)⟩,
    fun t => ?_, fun t => ?_⟩, fun s t ht => ?_⟩⟩
  · exact (congrArg H (Prod.ext (K.apply_zero t) (L.apply_zero t))).trans (h0 t)
  · exact (congrArg H (Prod.ext (K.apply_one t) (L.apply_one t))).trans
      ((H.apply_one _).trans (hq t).symm)
  · exact (congrArg H (Prod.ext (K.eq_fst s ht) (L.eq_fst s ht))).trans (h0 t)

/-- With the paths in the definition of the state sum the edges have the holonomies of the
system. -/
private theorem edgeLabel_paths (F : XFilling W τ₀ τ₁) :
    edgeLabel (φ : FundamentalGroup.Concat X x →* G) F.T W.charMap (fun v =>
      (F.isCharacteristicSystem.choose_spec.1.some.toHomotopy.evalAt (F.T.vertex v)).cast rfl
        (F.isCharacteristicSystem.choose_spec.2.1 v).symm) = fun e => φ (F.system e) := by
  funext e
  obtain ⟨q, hq, hs⟩ := F.isCharacteristicSystem.choose_spec.2.2 e
  have h := homotopic_evalAt F.isCharacteristicSystem.choose_spec.1.some.toHomotopy _
    (F.isCharacteristicSystem.choose_spec.2.1 e.1.1).symm
    (F.isCharacteristicSystem.choose_spec.2.1 e.1.2).symm hq
  have h' := Path.Homotopic.trans ⟨Path.Homotopy.transAssoc _ _ _⟩ h
  exact congrArg φ ((congrArg _ (Quotient.sound h')).trans hs)

/-- Example. Over a path connected space a triangulation of a cobordism that extends those of the
trivialized ends belongs to a filling if and only if it is of class `C¹`. -/
theorem exists_filling_iff [PathConnectedSpace X] (T : CobordismTriangulation W τ₀.T τ₁.T) :
    (∃ F : XFilling W τ₀ τ₁, F.toCobordismTriangulation = T) ↔ T.T.IsOfClass (𝓡∂ 3) 1 := by
  refine ⟨fun ⟨F, hF⟩ => hF ▸ F.isOfClass, fun hT => ?_⟩
  have hv := TuraevViroSanity.cobordismTriangulation_vertex T
  obtain ⟨δ₀, hb₀, hδ₀⟩ := τ₀.exists_paths
  obtain ⟨δ₁, hb₁, hδ₁⟩ := τ₁.exists_paths
  obtain ⟨ε, h₀, h₁⟩ := StateSumTheorySanity.exists_pathsExtend (x := x)
    T.isSubtriangulation₀.injective T.isSubtriangulation₁.injective (fun a b => (hv a b).2.2)
    (b := fun v => W.charMap (T.T.vertex v))
    (fun a => (congrArg W.charMap (vertex_incoming T a)).symm)
    (fun a => (congrArg W.charMap (vertex_outgoing T a)).symm) δ₀ δ₁
  exact ⟨.ofPaths T hT hb₀ hb₁ hδ₀ hδ₁ h₀ h₁, rfl⟩

/-- Example. The cylinder over a trivialized surface has a filling. -/
theorem exists_filling_cylinder [PathConnectedSpace X] (M : HQFT.XManifold.{u} X x 2)
    (τ : XTrivialization M) :
    ∃ (τ₀ : XTrivialization M.cylinderCobordism.xBase₀)
      (τ₁ : XTrivialization M.cylinderCobordism.xBase₁),
      τ₀.T = τ.T.mapHomeomorph M.cylinderData.base₀.toDiffeomorph.toHomeomorph ∧
        τ₁.T = τ.T.mapHomeomorph M.cylinderData.base₁.toDiffeomorph.toHomeomorph ∧
          Nonempty (XFilling M.cylinderCobordism τ₀ τ₁) := by
  have h {N : HQFT.XManifold.{u} X x 2} (e : M.XHomeomorph N) : ∃ τ' : XTrivialization N,
      τ'.T = τ.T.mapHomeomorph e.toDiffeomorph.toHomeomorph := by
    refine (XTrivializationSanity.exists_trivialization_iff _).2
      ⟨τ.isOfClass.map_diffeomorph e.toDiffeomorph, ?_⟩
    rw [← e.image_basepoints]
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨v, rfl⟩ := τ.basepoints_subset hp
    exact ⟨v, rfl⟩
  obtain ⟨τ₀, h₀⟩ := h M.cylinderData.base₀
  obtain ⟨τ₁, h₁⟩ := h M.cylinderData.base₁
  have hM := TuraevViroSanity.exists_cylinder_cobordismTriangulation M τ.T τ.isOfClass
  rw [← h₀, ← h₁] at hM
  obtain ⟨T, hT⟩ := hM
  exact ⟨τ₀, τ₁, h₀, h₁, ((exists_filling_iff T).2 hT).nonempty⟩

end Filling

section Sphere

/-- The 3-sphere with a loop at every vertex. -/
noncomputable abbrev sphereFilling (c : Fin 5 → Path x x) :
    XFilling (SphereCobordism.xCobordism x) (incoming x) (outgoing x) where
  toCobordismTriangulation := threeSphere x
  isOfClass := SphereCobordism.isOfClass_triangulation
  system := constSystem c
  isCharacteristicSystem := isCharacteristicSystem_constSystem c
  system_incoming e := e.1.1.elim0
  system_outgoing e := e.1.1.elim0

/-- Example. The boundary of the 4-simplex is a filling of the 3-sphere. -/
theorem exists_filling_sphere :
    ∃ F : XFilling (SphereCobordism.xCobordism (Circle.exp 0)) (incoming _) (outgoing _),
      F.T = SphereCobordism.triangulation :=
  ⟨sphereFilling threeLoops, rfl⟩

end Sphere

section Category

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C} {n : G → ℕ}
  {S : ∀ a, Fin (n a) → {Y : C // IsSimpleObject k Y}}

/-- The state sum depends on the paths only through the degrees of the edges. -/
private theorem gradedStateSum_congr {W : HQFT.XCobordism.{u} X x 2}
    {T₀ : TriangulationB W.xBase₀.M} {T₁ : TriangulationB W.xBase₁.M}
    (F : CobordismTriangulation W T₀ T₁) {ε δ : ∀ v, Path (W.charMap (F.T.vertex v)) x}
    (h : edgeLabel (φ : FundamentalGroup.Concat X x →* G) F.T W.charMap ε =
      edgeLabel (φ : FundamentalGroup.Concat X x →* G) F.T W.charMap δ) (α₀) (α₁) :
    F.gradedStateSum S φ ε α₀ α₁ = F.gradedStateSum S φ δ α₀ α₁ := by
  have hc₀ {a b : T₀.complex.toPreAbstractSimplicialComplex.OrdEdge → G}
      {β : T₁.complex.toPreAbstractSimplicialComplex.OrdEdge → G} (p : a = b)
      (y : Matrix (GradedColouring S T₁ β) (GradedColouring S T₀ a) k) :
      HEq (p ▸ y : Matrix (GradedColouring S T₁ β) (GradedColouring S T₀ b) k) y := by
    subst p
    exact HEq.refl _
  have hc₁ {a b : T₁.complex.toPreAbstractSimplicialComplex.OrdEdge → G}
      {β : T₀.complex.toPreAbstractSimplicialComplex.OrdEdge → G} (p : a = b)
      (y : Matrix (GradedColouring S T₁ a) (GradedColouring S T₀ β) k) :
      HEq (p ▸ y : Matrix (GradedColouring S T₁ b) (GradedColouring S T₀ β) k) y := by
    subst p
    exact HEq.refl _
  unfold DefectTQFT.CobordismTriangulation.gradedStateSum
  split_ifs with h₀ h₁ h₁
  · refine eq_of_heq ?_
    iterate 2 first | refine (hc₀ _ _).trans ?_ | refine (hc₁ _ _).trans ?_
    refine HEq.symm ?_
    iterate 2 first | refine (hc₀ _ _).trans ?_ | refine (hc₁ _ _).trans ?_
    unfold DefectTQFT.CobordismTriangulation.labelledStateSum
    rw [h]
    rfl
  · exact (h₁ (h ▸ h₀)).elim
  · exact (h₀ (h ▸ h₁)).elim
  all_goals rfl

/-- The state sum can be computed with any paths that give the holonomies of the system. -/
private theorem stateSum_eq {W : HQFT.XCobordism.{u} X x 2} {τ₀ : XTrivialization W.xBase₀}
    {τ₁ : XTrivialization W.xBase₁} (F : XFilling W τ₀ τ₁)
    {δ : ∀ v, Path (W.charMap (F.T.vertex v)) x}
    (h : edgeLabel (φ : FundamentalGroup.Concat X x →* G) F.T W.charMap δ =
      fun e => φ (F.system e)) :
    F.stateSum φ S = F.toCobordismTriangulation.gradedStateSum S φ δ (τ₀.holonomy φ)
      (τ₁.holonomy φ) :=
  gradedStateSum_congr F.toCobordismTriangulation ((edgeLabel_paths (φ := φ) F).trans h.symm) _ _

/-- Value. For every graded spherical fusion category and all loops at the vertices the state sum of
the 3-sphere is the inverse of the dimension of the component of degree one. -/
theorem stateSum_sphere (hγ : γ.IsGFusion k)
    (hS : ∀ a, γ.IsRepresentativeSimples k a fun i => (S a i : C)) (c : Fin 5 → Path x x) (c₁)
    (c₀) : (sphereFilling c).stateSum φ S c₁ c₀ =
      (PivotalCategoryB.categoryDim k fun i => (S 1 i : C))⁻¹ := by
  have key : ∀ ε : ∀ v, Path ((SphereCobordism.xCobordism x).charMap
        ((threeSphere x).T.vertex v)) x,
      edgeLabel (φ : FundamentalGroup.Concat X x →* G) (threeSphere x).T
        (SphereCobordism.xCobordism x).charMap ε = (fun e => φ (constSystem c e)) →
      ∀ α₀ α₁ c₁ c₀, (threeSphere x).gradedStateSum S φ ε α₀ α₁ c₁ c₀ =
        (PivotalCategoryB.categoryDim k fun i => (S 1 i : C))⁻¹ := by
    intro ε hε α₀ α₁ c₁ c₀
    have hm (t : (threeSphere x).T.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
        φ (constSystem c t.edge2) * φ (constSystem c t.edge0) = φ (constSystem c t.edge1) :=
      (map_mul φ _ _).symm.trans (congrArg φ
        (XTrivializationSanity.isCharacteristicSystem_mul
          (isCharacteristicSystem_constSystem c) t))
    unfold DefectTQFT.CobordismTriangulation.gradedStateSum
    split_ifs with h
    swap
    · exact (h ⟨funext fun e => e.1.1.elim0, funext fun e => e.1.1.elim0⟩).elim
    obtain ⟨rfl, rfl⟩ := h
    refine (congrFun (congrFun (FurtherTheory.fusionStateSum_eq
      (FurtherTheory.isGradedColours_of_isGFusion hγ hS)
        (threeSphere x).T.complex.toPreAbstractSimplicialComplex ..) _) _).trans ?_
    exact FurtherTheory.relativeStateSum_flatSphere hγ hS _
      (fun t => by rw [hε]; exact (hm t).symm) ..
  exact key _ (edgeLabel_paths (φ := φ) (sphereFilling c)) _ _ c₁ c₀

/-- Without colourings the state sum is zero. -/
private theorem gradedStateSum_eq_zero {W : HQFT.XCobordism.{u} X x 2}
    {T₀ : TriangulationB W.xBase₀.M} {T₁ : TriangulationB W.xBase₁.M}
    (F : CobordismTriangulation W T₀ T₁) (ε : ∀ v, Path (W.charMap (F.T.vertex v)) x)
    (hE : IsEmpty (GradedColouring S F.T
      (edgeLabel (φ : FundamentalGroup.Concat X x →* G) F.T W.charMap ε))) (α₀) (α₁) :
    F.gradedStateSum S φ ε α₀ α₁ = 0 := by
  classical
  ext c₁ c₀
  unfold DefectTQFT.CobordismTriangulation.gradedStateSum
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    refine (ite_congr rfl (fun _ => ?_) fun _ => rfl).trans (ite_self 0)
    exact (congrArg _ (Finset.sum_eq_zero fun c _ => (hE.false c).elim)).trans (mul_zero _)
  all_goals rfl

/-- Property. If no simple object has the degree of some edge the state sum is zero. -/
theorem stateSum_eq_zero {W : HQFT.XCobordism.{u} X x 2} {τ₀ : XTrivialization W.xBase₀}
    {τ₁ : XTrivialization W.xBase₁} (F : XFilling W τ₀ τ₁)
    (e : F.T.complex.toPreAbstractSimplicialComplex.OrdEdge)
    (he : n (φ (F.system e))⁻¹ = 0) : F.stateSum φ S = 0 := by
  classical
  have : IsEmpty (GradedColouring S F.T fun e => φ (F.system e)) := ⟨fun c => by
    obtain ⟨i, -, -⟩ := Finset.mem_map.1 (c.1 e).2
    exact absurd i.2 (by simp [he])⟩
  rw [← edgeLabel_paths (φ := φ) F] at this
  exact gradedStateSum_eq_zero F.toCobordismTriangulation _ this _ _

/-- Property. In a state sum theory the space of a trivialized surface is embedded in the functions
on its colourings, onto the image of a projector, and the map of a cobordism is the state sum of any
filling followed by the projector. -/
theorem exists_embedding_of_isStateSumTheory {H : HQFT.{u} X x 2 k}
    (h : IsStateSumTheory S γ φ H) :
    ∃ (p : ∀ (M : HQFT.XManifold.{u} X x 2) (τ : XTrivialization M),
        Matrix (τ.Colouring φ S) (τ.Colouring φ S) k)
      (emb : ∀ (M : HQFT.XManifold.{u} X x 2) (τ : XTrivialization M),
        H.space M →ₗ[k] (τ.Colouring φ S → k)),
      (∀ M τ, Function.Injective (emb M τ) ∧ p M τ * p M τ = p M τ ∧
        LinearMap.range (emb M τ) = LinearMap.range (p M τ).mulVecLin) ∧
      ∀ (W : HQFT.XCobordism.{u} X x 2) (τ₀ : XTrivialization W.xBase₀)
        (τ₁ : XTrivialization W.xBase₁) (F : XFilling W τ₀ τ₁) (y : H.space W.xBase₀),
        emb _ τ₁ (H.τ W y) = (p _ τ₁ * F.stateSum φ S).mulVec (emb _ τ₀ y) := by
  classical
  obtain ⟨-, -, -, -, p, hτ⟩ := h
  repeat obtain ⟨-, hτ⟩ := hτ
  choose δ hδ hα using fun (M : HQFT.XManifold.{u} X x 2) (τ : XTrivialization M) =>
    XTrivializationSanity.exists_hasLabelling τ φ
  obtain ⟨E, hE, hEτ⟩ : ∃ E : ∀ (M : HQFT.XManifold.{u} X x 2) (T : TriangulationB M.M)
      (_ : T.IsOfClass (𝓡 2) 1) (δ : ∀ v, Path (M.charMap (T.vertex v)) x)
      (α : T.complex.toPreAbstractSimplicialComplex.OrdEdge → G)
      (_ : edgeLabel (φ : FundamentalGroup.Concat X x →* G) T M.charMap δ = α),
      H.space M →ₗ[k] (GradedColouring S T α → k),
      (∀ M T h δ α hα, Function.Injective (E M T h δ α hα)) ∧
      ∀ (W : HQFT.XCobordism.{u} X x 2) (T₀ : TriangulationB W.xBase₀.M)
        (T₁ : TriangulationB W.xBase₁.M) (h₀ h₁ δ₀ δ₁ α₀ α₁ hα₀ hα₁)
        (F : CobordismTriangulation W T₀ T₁) (ε : ∀ v, Path (W.charMap (F.T.vertex v)) x),
        F.T.IsOfClass (𝓡∂ 3) 1 → PathsExtend F.ι₀ δ₀ ε → PathsExtend F.ι₁ δ₁ ε →
        ∀ y : H.space W.xBase₀, E W.xBase₁ T₁ h₁ δ₁ α₁ hα₁ (H.τ W y) =
          (F.gradedStateSum S φ ε α₀ α₁).mulVec (E W.xBase₀ T₀ h₀ δ₀ α₀ hα₀ y) := by
    refine ⟨fun M T h δ α hα => by
      subst hα
      exact (Submodule.subtype _).comp (p M T h δ).toLinearMap, ?_, ?_⟩
    · rintro M T h δ _ rfl
      exact Subtype.val_injective.comp (p M T h δ).injective
    · rintro W T₀ T₁ h₀ h₁ δ₀ δ₁ _ _ rfl rfl F ε hF e₀ e₁ y
      exact hτ W T₀ T₁ h₀ h₁ δ₀ δ₁ F ε hF e₀ e₁ y
  let emb (M : HQFT.XManifold.{u} X x 2) (τ : XTrivialization M) :
      H.space M →ₗ[k] (τ.Colouring φ S → k) :=
    E M τ.T τ.isOfClass (δ M τ) (τ.holonomy φ) (hα M τ)
  have hemb (M τ) : Function.Injective (emb M τ) := hE M τ.T τ.isOfClass _ _ _
  choose g hg using fun (M : HQFT.XManifold.{u} X x 2) (τ : XTrivialization M) =>
    (emb M τ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (hemb M τ))
  have hP (M τ) : (LinearMap.toMatrix' ((emb M τ).comp (g M τ))).mulVecLin =
      (emb M τ).comp (g M τ) := by
    rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
  refine ⟨fun M τ => LinearMap.toMatrix' ((emb M τ).comp (g M τ)), emb,
    fun M τ => ⟨hemb M τ, ?_, ?_⟩, fun W τ₀ τ₁ F y => ?_⟩
  · exact (LinearMap.toMatrix'_comp _ _).symm.trans (congrArg _ (LinearMap.ext fun y =>
      congrArg (emb M τ) (LinearMap.congr_fun (hg M τ) (g M τ y))))
  · rw [hP]
    refine le_antisymm ?_ (LinearMap.range_comp_le_range _ _)
    rintro _ ⟨z, rfl⟩
    exact ⟨emb M τ z, congrArg (emb M τ) (LinearMap.congr_fun (hg M τ) z)⟩
  · obtain ⟨ε, hε, h₀, h₁⟩ := exists_hasLabelling F (hδ _ τ₀) (hδ _ τ₁) (hα _ τ₀) (hα _ τ₁)
    have hy : emb _ τ₁ (H.τ W y) = (F.stateSum φ S).mulVec (emb _ τ₀ y) := by
      rw [stateSum_eq F hε]
      exact hEτ W τ₀.T τ₁.T τ₀.isOfClass τ₁.isOfClass _ _ _ _ _ _ F.toCobordismTriangulation ε
        F.isOfClass h₀ h₁ y
    rw [← Matrix.mulVec_mulVec, ← hy]
    exact ((LinearMap.congr_fun (hP _ τ₁) _).trans
      (congrArg (emb _ τ₁) (LinearMap.congr_fun (hg _ τ₁) (H.τ W y)))).symm

end Category

section Values

/-- Value. Vector spaces, with everything in degree one, give the value zero to the 3-sphere with
the loops that run `0`, `1`, `2`, `3`, `4` times round the circle. -/
theorem stateSum_loops (c₁) (c₀) :
    (⟨threeSphere _, SphereCobordism.isOfClass_triangulation, constSystem threeLoops,
      isCharacteristicSystem_constSystem _, fun e => e.1.1.elim0, fun e => e.1.1.elim0⟩ :
        XFilling (SphereCobordism.xCobordism (Circle.exp 0)) (incoming _)
          (outgoing _)).stateSum (circleEquiv _) NeutralLine.line c₁ c₀ = 0 := by
  let e : SphereCobordism.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge :=
    ⟨((0 : Fin 5), (1 : Fin 5)), (by decide : (0 : Fin 5) < 1),
      (FurtherTheory.mem_faces_sphere _).2 ⟨Finset.insert_nonempty _ _, by decide⟩⟩
  refine congrFun (congrFun (stateSum_eq_zero (sphereFilling threeLoops) e ?_) c₁) c₀
  refine (congrArg (fun a : Multiplicative ℤ => if a⁻¹ = 1 then 1 else 0)
    (circleEquiv_constSystem e)).trans (if_neg ?_)
  decide

end Values

section Lines

variable [Finite G] {k : Type w} [Field k]

/-- Value. For the vector spaces graded by a finite group the state sums are units. -/
theorem exists_stateSum_lines {W : HQFT.XCobordism.{u} X x 2} {τ₀ : XTrivialization W.xBase₀}
    {τ₁ : XTrivialization W.xBase₁} (F : XFilling W τ₀ τ₁) (c₁) (c₀) :
    ∃ z : kˣ, F.stateSum φ (StateSumTheorySanity.lines k G) c₁ c₀ = z := by
  have h := edgeLabel_paths (φ := φ) F
  rw [stateSum_eq F h]
  exact StateSumTheorySanity.exists_gradedStateSum_lines _ _ _ _
    (fun e d hd => (congrFun h d).trans (congrArg φ (F.system_incoming e d hd) :))
    (fun e d hd => (congrFun h d).trans (congrArg φ (F.system_outgoing e d hd) :)) c₁ c₀

end Lines

end Published3.XFillingSanity
