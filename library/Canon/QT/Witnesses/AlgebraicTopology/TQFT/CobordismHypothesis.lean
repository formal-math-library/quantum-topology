import Canon.AlgebraicTopology.TQFT.CobordismHypothesis
import Canon.AlgebraicTopology.TQFT.CobordismHypothesis.Sanity

open CategoryTheory Limits Opposite Set Bundle Manifold Topology Simplicial
open scoped Manifold ContDiff

noncomputable section

universe u

namespace QT.Witnesses.CobordismHypothesis

/-- An isomorphism of Delta-generated spaces is a weak homotopy equivalence: its inverse inverts
the induced maps on `π₀` and on every `πₙ`. -/
theorem weakHomotopyEquivalences_of_isIso {X Y : DeltaGenerated.{u}} (f : X ⟶ Y) (hf : IsIso f) :
    DeltaGenerated.weakHomotopyEquivalences f := by
  obtain ⟨g, hfg, hgf⟩ := hf.out
  have hgf' : ∀ x, g.hom.hom (f.hom.hom x) = x := fun x =>
    congrArg (fun h : X ⟶ X => h.hom.hom x) hfg
  have hfg' : ∀ y, f.hom.hom (g.hom.hom y) = y := fun y =>
    congrArg (fun h : Y ⟶ Y => h.hom.hom y) hgf
  refine ⟨⟨fun a b hab => ?_, fun b => ?_⟩, fun n x => ⟨fun a b hab => ?_, fun b => ?_⟩⟩
  · obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective a
    obtain ⟨b, rfl⟩ := ZerothHomotopy.mk_surjective b
    change ZerothHomotopy.mk (f.hom.hom a) = ZerothHomotopy.mk (f.hom.hom b) at hab
    have h : Joined (f.hom.hom a) (f.hom.hom b) := Quotient.exact hab
    have h' := h.map g.hom.hom.continuous
    rw [hgf', hgf'] at h'
    exact ZerothHomotopy.sound h'.somePath
  · obtain ⟨b, rfl⟩ := ZerothHomotopy.mk_surjective b
    exact ⟨ZerothHomotopy.mk (g.hom.hom b), congrArg ZerothHomotopy.mk (hfg' b)⟩
  · induction a using Quotient.inductionOn' with | h p => ?_
    induction b using Quotient.inductionOn' with | h q => ?_
    try simp only [Quotient.map'_mk''] at hab
    have h2 := ContinuousMap.HomotopicRel.comp_continuousMap (Quotient.exact' hab) g.hom.hom
    have e1 : g.hom.hom.comp (f.hom.hom.comp p.1) = p.1 := ContinuousMap.ext fun t => hgf' _
    have e2 : g.hom.hom.comp (f.hom.hom.comp q.1) = q.1 := ContinuousMap.ext fun t => hgf' _
    refine Quotient.sound' ?_
    show p.1.HomotopicRel q.1 (Cube.boundary (Fin n))
    rw [← e1, ← e2]
    exact h2
  · induction b using Quotient.inductionOn' with | h q => ?_
    refine ⟨Quotient.mk' ⟨g.hom.hom.comp q.1, fun t ht => ?_⟩, ?_⟩
    · rw [ContinuousMap.comp_apply, q.2 t ht, hgf']
    · exact congrArg Quotient.mk' (GenLoop.ext _ _ fun t => hfg' (q t))

section ConstComp

variable {J : Type*} [Category J] (F : SimplexCategoryᵒᵖ ⥤ J) (D : DeltaGenerated.{u})

/-- The simplicial space `F ⋙ const D`, constant at `D`. -/
abbrev constComp : SimplicialObject DeltaGenerated.{u} := F ⋙ (Functor.const J).obj D

/-- Every structure map of a constant simplicial space is a weak homotopy equivalence. -/
theorem weakHomotopyEquivalences_constComp_map {a b : SimplexCategoryᵒᵖ} (f : a ⟶ b) :
    DeltaGenerated.weakHomotopyEquivalences ((constComp F D).map f) :=
  weakHomotopyEquivalences_of_isIso _ (by change IsIso (𝟙 D); infer_instance)

/-- The legs of the spine multiequalizer of a constant simplicial space at the vertices all
agree with the leg at the vertex `0`. -/
theorem ι_spineIndex_inl (m : ℕ) (j : Fin (m + 1)) :
    Multiequalizer.ι ((constComp F D).spineIndex m) (Sum.inl j) =
      Multiequalizer.ι ((constComp F D).spineIndex m) (Sum.inl 0) := by
  have hc : ∀ i : Fin m, Multiequalizer.ι ((constComp F D).spineIndex m) (Sum.inr i) =
      Multiequalizer.ι ((constComp F D).spineIndex m) (Sum.inl i.castSucc) := fun i => by
    have h := Multiequalizer.condition ((constComp F D).spineIndex m) (Sum.inl i)
    exact (Category.comp_id _).symm.trans (h.trans (Category.comp_id _))
  have hs : ∀ i : Fin m, Multiequalizer.ι ((constComp F D).spineIndex m) (Sum.inr i) =
      Multiequalizer.ι ((constComp F D).spineIndex m) (Sum.inl i.succ) := fun i => by
    have h := Multiequalizer.condition ((constComp F D).spineIndex m) (Sum.inr i)
    exact (Category.comp_id _).symm.trans (h.trans (Category.comp_id _))
  induction j using Fin.induction with
  | zero => rfl
  | succ i ih => rw [← hs i, hc i, ih]

/-- The legs of the spine multiequalizer of a constant simplicial space at the edges agree with
the leg at the vertex `0`. -/
theorem ι_spineIndex_inr (m : ℕ) (i : Fin m) :
    Multiequalizer.ι ((constComp F D).spineIndex m) (Sum.inr i) =
      Multiequalizer.ι ((constComp F D).spineIndex m) (Sum.inl 0) := by
  have h := Multiequalizer.condition ((constComp F D).spineIndex m) (Sum.inr i)
  have hs : Multiequalizer.ι ((constComp F D).spineIndex m) (Sum.inr i) =
      Multiequalizer.ι ((constComp F D).spineIndex m) (Sum.inl i.succ) := by
    exact (Category.comp_id _).symm.trans (h.trans (Category.comp_id _))
  exact hs.trans (ι_spineIndex_inl F D m i.succ)

/-- The Segal map of a constant simplicial space is an isomorphism (inverse: any leg). -/
theorem isIso_segalMap_constComp (m : ℕ) : IsIso ((constComp F D).segalMap m) := by
  refine ⟨Multiequalizer.ι ((constComp F D).spineIndex m) (Sum.inl 0), ?_, ?_⟩
  · exact Multiequalizer.lift_ι _ _ _ _ _
  · refine Multiequalizer.hom_ext _ _ _ fun a => ?_
    rcases a with j | i
    · have e : (constComp F D).segalMap m ≫
          Multiequalizer.ι ((constComp F D).spineIndex m) (Sum.inl j) = 𝟙 D :=
        Multiequalizer.lift_ι _ _ _ _ _
      exact (Category.assoc _ _ _).trans ((whisker_eq _ e).trans ((Category.comp_id _).trans
        ((ι_spineIndex_inl F D m j).symm.trans (Category.id_comp _).symm)))
    · have e : (constComp F D).segalMap m ≫
          Multiequalizer.ι ((constComp F D).spineIndex m) (Sum.inr i) = 𝟙 D :=
        Multiequalizer.lift_ι _ _ _ _ _
      exact (Category.assoc _ _ _).trans ((whisker_eq _ e).trans ((Category.comp_id _).trans
        ((ι_spineIndex_inr F D m i).symm.trans (Category.id_comp _).symm)))

/-- The Segal maps of a constant simplicial space are weak homotopy equivalences. -/
theorem weakHomotopyEquivalences_segalMap_constComp (m : ℕ) :
    DeltaGenerated.weakHomotopyEquivalences ((constComp F D).segalMap m) :=
  weakHomotopyEquivalences_of_isIso _ (isIso_segalMap_constComp F D m)

end ConstComp

/-- A discrete space is `X`-generated for every family `X`: its topology is the finest one. -/
instance isGeneratedBy_of_discreteTopology {ι : Type*} (X : ι → Type*)
    [∀ i, TopologicalSpace (X i)] (Y : Type*) [TopologicalSpace Y] [DiscreteTopology Y] :
    IsGeneratedBy X Y :=
  (IsGeneratedBy.iff_le_generatedBy (X := X) (Y := Y)).2
    ((DiscreteTopology.eq_bot (α := Y)).le.trans bot_le)

section Gamma

variable {M : Type u} [AddCommMonoid M] [TopologicalSpace M] [DiscreteTopology M]

variable (M) in
/-- `M^l` as a discrete Delta-generated space. -/
abbrev pt (l : ℕ) : DeltaGenerated.{u} := DeltaGenerated.of (Fin l → M)

/-- A map `M^l → M^{l'}` as a morphism of Delta-generated spaces (the source is discrete). -/
def ptHom {l l' : ℕ} (f : (Fin l → M) → (Fin l' → M)) : pt M l ⟶ pt M l' :=
  ObjectProperty.homMk (TopCat.ofHom ⟨f, (continuous_of_discreteTopology : Continuous f)⟩)

theorem ptHom_apply {l l' : ℕ} (f : (Fin l → M) → (Fin l' → M)) (m : Fin l → M) :
    (ptHom f).hom.hom m = f m :=
  rfl

theorem ptHom_id {l : ℕ} (f : (Fin l → M) → (Fin l → M)) (hf : ∀ m, f m = m) :
    ptHom f = 𝟙 (pt M l) :=
  ObjectProperty.hom_ext _ (TopCat.hom_ext (ContinuousMap.ext fun m => hf m))

theorem ptHom_comp {l l' l'' : ℕ} (f : (Fin l → M) → (Fin l' → M))
    (g : (Fin l' → M) → (Fin l'' → M)) : ptHom f ≫ ptHom g = ptHom (g ∘ f) :=
  ObjectProperty.hom_ext _ (TopCat.hom_ext (ContinuousMap.ext fun _ => rfl))

/-- The map `M^l → M^{l'}` induced by a pointed map `φ : ⟨l⟩ → ⟨l'⟩`: the sum over the fibres,
`(φ_* m)(j) = ∑_{φ(i) = j} m(i)`. -/
def pushforward {l l' : ℕ} (φ : Option (Fin l) → Option (Fin l')) (m : Fin l → M)
    (j : Fin l') : M :=
  ∑ i : Fin l, if φ (some i) = some j then m i else 0

theorem pushforward_id {l : ℕ} (m : Fin l → M) :
    pushforward (id : Option (Fin l) → Option (Fin l)) m = m := by
  funext j
  simp [pushforward]

theorem sum_ite_pushforward_aux {l' l'' : ℕ} (ψ : Option (Fin l') → Option (Fin l''))
    (hψ : ψ none = none) (o : Option (Fin l')) (a : M) (j : Fin l'') :
    (∑ j' : Fin l', if ψ (some j') = some j then (if o = some j' then a else 0) else 0) =
      if ψ o = some j then a else 0 := by
  cases o with
  | none => simp [hψ]
  | some j₀ =>
    rw [Finset.sum_eq_single j₀]
    · simp
    · intro j' _ hne
      simp [Ne.symm hne]
    · intro h
      exact absurd (Finset.mem_univ _) h

theorem pushforward_comp {l l' l'' : ℕ} (φ : Option (Fin l) → Option (Fin l'))
    (ψ : Option (Fin l') → Option (Fin l'')) (hψ : ψ none = none) (m : Fin l → M) :
    pushforward (ψ ∘ φ) m = pushforward ψ (pushforward φ m) := by
  funext j
  simp only [pushforward, Function.comp_apply]
  calc (∑ i : Fin l, if ψ (φ (some i)) = some j then m i else 0)
      = ∑ i : Fin l, ∑ j' : Fin l',
          if ψ (some j') = some j then (if φ (some i) = some j' then m i else 0) else 0 :=
        Finset.sum_congr rfl fun i _ => (sum_ite_pushforward_aux ψ hψ (φ (some i)) (m i) j).symm
    _ = ∑ j' : Fin l', ∑ i : Fin l,
          if ψ (some j') = some j then (if φ (some i) = some j' then m i else 0) else 0 :=
        Finset.sum_comm
    _ = ∑ j' : Fin l', if ψ (some j') = some j then
          (∑ i : Fin l, if φ (some i) = some j' then m i else 0) else 0 :=
        Finset.sum_congr rfl fun j' _ => by
          by_cases h : ψ (some j') = some j <;> simp [h]

/-- The collapse `δ_i : ⟨l⟩ → ⟨1⟩`, spelled as in the module's `special` field. -/
def collapseFun {l : ℕ} (i : Fin l) (x : Option (Fin l)) : Option (Fin 1) :=
  x.bind fun j => if j = i then some 0 else none

theorem pushforward_collapseFun {l : ℕ} (i : Fin l) (m : Fin l → M) (j : Fin 1) :
    pushforward (collapseFun i) m j = m i := by
  have hj : j = 0 := by
    first
    | exact Fin.fin_one_eq_zero j
    | exact Subsingleton.elim j 0
  subst hj
  simp only [pushforward, collapseFun]
  rw [Finset.sum_eq_single i]
  · simp
  · intro i' _ hne
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Segal's `Γ^op`, as in the module. -/
local notation "Γᵒᵖ" => InducedCategory Pointed fun l : ℕ => Pointed.of (none : Option (Fin l))

variable (M) in
/-- The Γ-object `⟨l⟩ ↦ M^l` of `M`, constant in every simplicial direction. -/
def gammaObj (n : ℕ) : Γᵒᵖ ⥤ NFoldSimplicialObject n DeltaGenerated.{u} where
  obj l := (Functor.const _).obj (pt M l)
  map {l l'} φ := (Functor.const _).map (ptHom (pushforward φ.hom.toFun))
  map_id l := by
    have h : pushforward (𝟙 l : l ⟶ l).hom.toFun = (id : (Fin l → M) → Fin l → M) :=
      funext fun m => pushforward_id m
    rw [h, ptHom_id id fun _ => rfl, CategoryTheory.Functor.map_id]
  map_comp {l l' l''} f g := by
    have h : pushforward (f ≫ g).hom.toFun =
        pushforward g.hom.toFun ∘ pushforward (M := M) f.hom.toFun :=
      funext fun m => pushforward_comp f.hom.toFun g.hom.toFun g.hom.map_point m
    rw [h, ← ptHom_comp, CategoryTheory.Functor.map_comp]

variable (M) in
theorem subsingleton_pt_zero : Subsingleton (pt M 0) :=
  inferInstanceAs (Subsingleton (Fin 0 → M))

variable (M) in
/-- The unique point of `M^0`. -/
def ptZero : pt M 0 := (show Fin 0 → M from fun i => Fin.elim0 i)

variable (M) in
/-- `M^l` with the collapse projections, a fan over `l` copies of `M^1`. -/
def collapseFan (l : ℕ) : Fan fun _ : Fin l => pt M 1 :=
  Fan.mk (pt M l) fun i => ptHom (pushforward (collapseFun i))

variable (M) in
/-- The lift of a fan `s` over `l` copies of `M^1` to `M^l`: `x ↦ (i ↦ s_i(x)(0))`. -/
def collapseLift {l : ℕ} (s : Fan fun _ : Fin l => pt M 1) : s.pt ⟶ pt M l :=
  ObjectProperty.homMk (TopCat.ofHom
    ⟨fun x => (fun i : Fin l => (s.proj i).hom.hom x 0 : Fin l → M),
      continuous_pi fun i => (continuous_apply (0 : Fin 1)).comp (s.proj i).hom.hom.continuous⟩)

variable (M) in
/-- `M^l` is the product of `l` copies of `M^1` along the collapse maps. -/
def collapseFan_isLimit (l : ℕ) : IsLimit (collapseFan M l) :=
  Fan.IsLimit.mk _ (fun s => collapseLift M s)
    (fun s i => ObjectProperty.hom_ext _ (TopCat.hom_ext (ContinuousMap.ext fun x =>
      funext fun j => by
        show pushforward (collapseFun i) (fun i' => (s.proj i').hom.hom x 0) j =
          (s.proj i).hom.hom x j
        exact (pushforward_collapseFun i _ j).trans
          (congrArg ((s.proj i).hom.hom x) (Subsingleton.elim (0 : Fin 1) j)))))
    (fun s m hm => ObjectProperty.hom_ext _ (TopCat.hom_ext (ContinuousMap.ext fun x =>
      funext fun i => by
        show m.hom.hom x i = (s.proj i).hom.hom x 0
        exact (pushforward_collapseFun i (m.hom.hom x) 0).symm.trans
          (congrArg (fun φ : s.pt ⟶ pt M 1 => φ.hom.hom x 0) (hm i)))))

variable (M) in
/-- The map `M^l → (M^1)^l` of the Segal condition for `Γ` is an isomorphism. -/
theorem isIso_collapseLift (l : ℕ) :
    IsIso (Pi.lift fun i : Fin l => ptHom (pushforward (M := M) (collapseFun i))) := by
  have h : (Pi.lift fun i : Fin l => ptHom (pushforward (M := M) (collapseFun i))) =
      (IsLimit.conePointUniqueUpToIso (collapseFan_isLimit M l) (limit.isLimit _)).hom :=
    Pi.hom_ext _ _ fun i => by
      rw [Pi.lift_π]
      exact (IsLimit.conePointUniqueUpToIso_hom_comp (collapseFan_isLimit M l)
        (limit.isLimit _) ⟨i⟩).symm
  rw [h]
  exact ⟨_, Iso.hom_inv_id _, Iso.inv_hom_id _⟩

variable (M) in
/-- The discrete symmetric monoidal (∞,n)-category of the additive commutative monoid `M`: the
special Γ-object `⟨l⟩ ↦ M^l`, constant in every simplicial direction. Its homotopy category is
the discrete symmetric monoidal category `(M, +)`. -/
def ofAddCommMonoid (n : ℕ) : SpecialSegalGammaObject.{u} n where
  toGamma := gammaObj M n
  satisfiesStrictSegal l p k m := weakHomotopyEquivalences_segalMap_constComp _ _ m
  globular l p k k' :=
    weakHomotopyEquivalences_of_isIso _ (by change IsIso (𝟙 (pt M l)); infer_instance)
  special_zero k :=
    CategoryTheory.SpecialSegalGammaObject.weakHomotopyEquivalences_of_subsingleton
      (subsingleton_pt_zero M) ⟨fun _ _ => rfl⟩ (ptZero M) _
  special l k := weakHomotopyEquivalences_of_isIso _ (isIso_collapseLift M l)

end Gamma

/-- The discrete symmetric monoidal (∞,n)-category `(ℕ, +)`, built from the commutative monoid
`ℕ` on one generator via `ofAddCommMonoid` (§7.1, approach (2): a Γ-object in Segal
`n`-categories). -/
def natGamma (n : ℕ) : SpecialSegalGammaObject.{0} n :=
  ofAddCommMonoid (M := ℕ) n

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ¹" => EuclideanSpace ℝ (Fin 1)

/-- The blackboard framing of the plane: the standard trivialization `Tℝ² = ℝ² × ℝ²`. -/
def blackboardFraming :
    Bundle.Framing ℝ (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2) : ℝ² → Type) where
  toTrivialization := trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2)) (0 : ℝ²)
  baseSet_eq_univ := OpenPartialHomeomorph.refl_source _
  isLinear := inferInstance

/-- The `x`-axis `{p | p 1 = 0}` of the plane: the germ line. -/
def axis : Set ℝ² := {p | p 1 = 0}

theorem isClosed_axis : IsClosed axis :=
  isClosed_singleton.preimage (EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ).continuous

/-- `ℝ¹ ≃ ℝ`, `u ↦ u 0`. -/
def lineEquiv : ℝ¹ ≃L[ℝ] ℝ :=
  (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)

/-- `ℝ¹ × ℝ¹ ≃ ℝ²`, `(u, v) ↦ (u 0, v 0)`. -/
def planeEquiv : (ℝ¹ × ℝ¹) ≃L[ℝ] ℝ² :=
  (lineEquiv.prodCongr lineEquiv).trans
    ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm)

theorem planeEquiv_apply_zero (u v : ℝ¹) : planeEquiv (u, v) 0 = u 0 := rfl

theorem planeEquiv_apply_one (u v : ℝ¹) : planeEquiv (u, v) 1 = v 0 := rfl

theorem planeEquiv_mem_axis (u : ℝ¹) : planeEquiv (u, 0) ∈ axis := by
  show planeEquiv (u, 0) 1 = 0
  rw [planeEquiv_apply_one]
  rfl

/-- The axis is homeomorphic to `ℝ¹` by the first coordinate. -/
def axisHomeomorph : axis ≃ₜ ℝ¹ where
  toFun w := WithLp.toLp 2 fun _ => (w : ℝ²) 0
  invFun u := ⟨planeEquiv (u, 0), planeEquiv_mem_axis u⟩
  left_inv w := by
    apply Subtype.ext
    ext i
    fin_cases i
    · exact planeEquiv_apply_zero _ _
    · exact (planeEquiv_apply_one _ _).trans (show (w : ℝ²) 1 = 0 from w.2).symm
  right_inv u := by
    ext i
    fin_cases i
    exact planeEquiv_apply_zero _ _
  continuous_toFun :=
    (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 1 => ℝ)).comp (continuous_pi fun _ =>
      (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).continuous.comp continuous_subtype_val)
  continuous_invFun :=
    (planeEquiv.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _

/-- The chart of the axis. -/
def axisChart : OpenPartialHomeomorph axis ℝ¹ := axisHomeomorph.toOpenPartialHomeomorph

theorem axisChart_source : axisChart.source = univ :=
  Homeomorph.toOpenPartialHomeomorph_source _

/-- The axis as a charted space over `ℝ¹`, with the single chart `axisChart`. -/
@[instance_reducible]
def axisChartedSpace : ChartedSpace ℝ¹ axis := axisChart.singletonChartedSpace axisChart_source

/-- The axis is an embedded `1`-dimensional submanifold of the plane: `axis ∈ ψ_1(ℝ²)`. -/
theorem axis_mem : axis ∈ embeddedSubmanifolds (𝓡 2) ℝ² 1 := by
  let _ : ChartedSpace ℝ¹ axis := axisChartedSpace
  have : IsManifold (𝓡 1) ∞ axis := axisChart.isManifold_singleton axisChart_source
  refine ⟨isClosed_axis, ?_, inferInstance, inferInstance, ?_, IsEmbedding.subtypeVal⟩
  · simp [ModelWithCorners.Boundaryless.boundary_eq_empty]
  · refine ⟨ℝ¹, inferInstance, inferInstance, fun x => ?_⟩
    refine IsImmersionAtOfComplement.mk_of_charts planeEquiv axisChart
      (OpenPartialHomeomorph.refl ℝ²) (by rw [axisChart_source]; exact mem_univ _)
      (by rw [OpenPartialHomeomorph.refl_source]; exact mem_univ _)
      (IsManifold.chart_mem_maximalAtlas x) (IsManifold.subset_maximalAtlas (by simp))
      (by rw [axisChart_source, OpenPartialHomeomorph.refl_source]; exact fun _ _ => mem_univ _)
      (fun u _ => rfl)

/-- A point of the plane with its blackboard framing, the `x`-axis as its 1-manifold germ: an
object of the germ model of `Bord_2^fr`. -/
def blackboardPoint : Bordism.FramedSurfaceGerm.{0} where
  S := ℝ²
  framing := blackboardFraming
  line := axis
  line_mem := axis_mem
  core := {0}
  isCompact_core := isCompact_singleton
  core_subset_line := Set.singleton_subset_iff.2 rfl
  finite_frontier :=
    ((Set.finite_singleton (0 : ℝ²)).preimage Subtype.val_injective.injOn).subset
      (isClosed_singleton.preimage continuous_subtype_val).frontier_subset
  finite_or_regularClosed := Or.inl (Set.finite_singleton 0)

theorem blackboardPoint_S : blackboardPoint.S = ℝ² := rfl

theorem blackboardPoint_core : blackboardPoint.core = ({0} : Set ℝ²) := rfl

/-- The closed arc `[0, 1] × {0}` on the axis. -/
def arc : Set ℝ² := (fun t : ℝ => planeEquiv (WithLp.toLp 2 fun _ => t, 0)) '' Icc 0 1

theorem arc_subset_axis : arc ⊆ axis := by
  rintro _ ⟨t, -, rfl⟩
  exact planeEquiv_mem_axis _

theorem isCompact_arc : IsCompact arc :=
  isCompact_Icc.image (planeEquiv.continuous.comp (((PiLp.continuous_toLp (p := 2)
    (β := fun _ : Fin 1 => ℝ)).comp (continuous_pi fun _ => continuous_id)).prodMk
    continuous_const))

/-- The axis as a copy of `ℝ`. -/
def axisReal : axis ≃ₜ ℝ := axisHomeomorph.trans lineEquiv.toHomeomorph

theorem axisReal_apply (w : axis) : axisReal w = (w : ℝ²) 0 := rfl

theorem preimage_arc : ((↑) ⁻¹' arc : Set axis) = axisReal ⁻¹' Icc 0 1 := by
  ext w
  constructor
  · rintro ⟨t, ht, hw⟩
    have h0 : (w : ℝ²) 0 = t := by
      rw [← hw]
      exact planeEquiv_apply_zero _ _
    show axisReal w ∈ Icc 0 1
    rw [axisReal_apply, h0]
    exact ht
  · intro hw
    refine ⟨(w : ℝ²) 0, hw, ?_⟩
    ext i
    fin_cases i
    · exact planeEquiv_apply_zero _ _
    · exact (planeEquiv_apply_one _ _).trans (show (w : ℝ²) 1 = 0 from w.2).symm

theorem finite_frontier_arc : (frontier ((↑) ⁻¹' arc : Set axis)).Finite := by
  rw [preimage_arc, ← axisReal.preimage_frontier, frontier_Icc zero_le_one]
  exact ((Set.finite_singleton (1 : ℝ)).insert 0).preimage axisReal.injective.injOn

theorem regularClosed_arc :
    closure (interior ((↑) ⁻¹' arc : Set axis)) = (↑) ⁻¹' arc := by
  rw [preimage_arc, ← axisReal.preimage_interior, ← axisReal.preimage_closure, interior_Icc,
    closure_Ioo zero_ne_one]

/-- The arc `[0, 1] × {0}` in the plane with its blackboard framing, the `x`-axis as its germ
line: a 1-morphism of the germ model of `Bord_2^fr` (an arc immersed in the plane with the
induced blackboard framing, Schommer-Pries §15, Figure 4). -/
def blackboardArc : Bordism.FramedSurfaceGerm.{0} where
  S := ℝ²
  framing := blackboardFraming
  line := axis
  line_mem := axis_mem
  core := arc
  isCompact_core := isCompact_arc
  core_subset_line := arc_subset_axis
  finite_frontier := finite_frontier_arc
  finite_or_regularClosed := Or.inr regularClosed_arc

theorem blackboardArc_core : blackboardArc.core = arc := rfl

end QT.Witnesses.CobordismHypothesis
