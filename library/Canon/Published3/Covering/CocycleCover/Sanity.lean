import Canon.Published3.Covering.CocycleCover
import Canon.Lemmas.Links3.Covering.CircleCochain
import Canon.Lemmas.SingularCohomology.Basic
import Canon.Lemmas.Topology.TwoPointFibres

/-!
# Tests for the covering space of a singular cocycle
-/

noncomputable section

open AlgebraicTopology Topology

namespace Published3

namespace CocycleCoverSanity

universe u v

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] {G : Type v} [AddCommGroup G]
  {p : C(E, X)} {a : singularCochain X G 1} {b : E → G}

/-- The coboundary of a function on the points is the difference of its values at the ends of a
path. -/
theorem singularCoboundary_ofPath (b : E → G) {x y : E} (γ : Path x y) :
    singularCoboundary ℤ E G 0 (b ∘ TopCat.toSSetObj₀Equiv) (SingularSimplex.ofPath γ) =
      b y - b x := by
  change ∑ i : Fin 2, ((-1) ^ (i : ℕ) : ℤ) • b (TopCat.toSSetObj₀Equiv
    ((TopCat.toSSet.obj (TopCat.of E)).δ i (SingularSimplex.ofPath γ))) = _
  rw [Fin.sum_univ_two, SingularSimplex.δ_zero_ofPath, SingularSimplex.δ_one_ofPath]
  change ((-1) ^ 0 : ℤ) • b y + ((-1) ^ 1 : ℤ) • b x = _
  simp [sub_eq_add_neg]

/-- Along a path of `E` the label grows by the value of `a` on the image of the path. -/
theorem apply_ofPath (h : IsCocycleCover p a b) {x y : E} (γ : Path x y) :
    a (SingularSimplex.ofPath (γ.map p.continuous)) = b y - b x := by
  refine Eq.trans ?_ ((congrFun h.coboundary (SingularSimplex.ofPath γ)).trans
    (singularCoboundary_ofPath b γ))
  refine congrArg a (SingularSimplex.ext_toMap fun s => ?_)
  rw [SingularSimplex.toMap_ofPath]
  exact (congrArg p (SingularSimplex.toMap_ofPath γ s)).symm

/-- A path of `E` over a loop of `X` is a loop exactly when `a` vanishes on the loop of `X`. So the
loops of `X` that lift to loops are those with the value zero. -/
theorem apply_eq_zero_iff (h : IsCocycleCover p a b) {x y : E} (γ : Path x y) (hxy : p x = p y) :
    a (SingularSimplex.ofPath (γ.map p.continuous)) = 0 ↔ x = y := by
  rw [apply_ofPath h, sub_eq_zero]
  exact ⟨fun H => (h.bijOn _).injOn hxy rfl H.symm, fun H => by rw [H]⟩

/-- Every singular simplex of `X` has exactly one lift with a given label at the vertex `0`. -/
theorem existsUnique_lift (h : IsCocycleCover p a b) {n : ℕ}
    (f : C(stdSimplex ℝ (Fin (n + 1)), X)) (g : G) :
    ∃! F : C(stdSimplex ℝ (Fin (n + 1)), E), p.comp F = f ∧ b (F (stdSimplex.vertex 0)) = g := by
  have : ContractibleSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  have : LocallyPathConnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).locallyPathConnectedSpace
  obtain ⟨e, he, rfl⟩ := (h.bijOn (f (stdSimplex.vertex 0))).surjOn (Set.mem_univ g)
  obtain ⟨F, ⟨hF, hpF⟩, hu⟩ := h.isCoveringMap.existsUnique_continuousMap_lifts f
    (stdSimplex.vertex 0) e he
  refine ⟨F, ⟨ContinuousMap.ext (congrFun hpF), congrArg b hF⟩, fun F' ⟨h1, h2⟩ => hu F' ⟨?_, ?_⟩⟩
  · exact (h.bijOn (f (stdSimplex.vertex 0))).injOn
      (congrArg (fun k => k (stdSimplex.vertex 0)) h1) he h2
  · exact congrArg DFunLike.coe h1

/-- The cochain `a` is a cocycle. -/
theorem mem_singularCocycles (h : IsCocycleCover p a b) : a ∈ singularCocyclesB ℤ X G 1 := by
  refine LinearMap.mem_ker.mpr (funext fun σ => ?_)
  obtain ⟨F, ⟨hF, -⟩, -⟩ := existsUnique_lift h (SingularSimplex.toMap σ) 0
  have := congrFun (singularCochainMap_singularCoboundary ℤ G 1 p a) (SingularSimplex.ofMap F)
  rw [h.coboundary, singularCoboundary_sq_apply] at this
  refine Eq.trans (congrArg _ ?_) this
  exact (SingularSimplex.ofMap_toMap σ).symm.trans (congrArg SingularSimplex.ofMap hF.symm)

/-- A path-connected covering space with more than one sheet does not belong to the cocycle zero. -/
theorem not_isCocycleCover_zero [PathConnectedSpace E] [Nontrivial G] :
    ¬ IsCocycleCover p (0 : singularCochain X G 1) b := by
  intro h
  obtain ⟨e⟩ : Nonempty E := inferInstance
  obtain ⟨g, hg⟩ := exists_ne (b e)
  obtain ⟨e', he', rfl⟩ := (h.bijOn (p e)).surjOn (Set.mem_univ g)
  exact hg (sub_eq_zero.mp (apply_ofPath h (PathConnectedSpace.somePath e e')).symm)

/-- The product of `X` with the discrete group is the covering of every coboundary. -/
theorem isCocycleCover_fst {G : Type u} [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]
    (c : X → G) : IsCocycleCover (ContinuousMap.fst : C(X × G, X))
      (singularCoboundary ℤ X G 0 (c ∘ TopCat.toSSetObj₀Equiv)) (fun y => y.2 + c y.1) := by
  refine ⟨?_, fun x => ⟨fun _ _ => trivial, ?_, fun g _ => ⟨(x, g - c x), rfl, ?_⟩⟩, ?_⟩
  · exact isCoveringMap_fst_of_discreteTopology G
  · rintro ⟨_, g⟩ rfl ⟨x', g'⟩ (h : x' = _) (h' : g + c _ = g' + c x')
    subst h
    exact Prod.ext rfl (add_right_cancel h')
  · exact sub_add_cancel g (c x)
  · suffices H : ∀ {y z : X × G} (γ : Path y z), singularCochainMap ℤ G 1 ContinuousMap.fst
        (singularCoboundary ℤ X G 0 (c ∘ TopCat.toSSetObj₀Equiv)) (SingularSimplex.ofPath γ) =
          singularCoboundary ℤ (X × G) G 0 ((fun y => y.2 + c y.1) ∘ TopCat.toSSetObj₀Equiv)
            (SingularSimplex.ofPath γ) from
      funext fun σ => SingularSimplex.ofPath_edgePath σ ▸ H (SingularSimplex.edgePath σ)
    intro y z γ
    have h : y.2 = z.2 := by
      have := PreconnectedSpace.constant (f := fun t => (γ t).2) inferInstance
        (continuous_snd.comp γ.continuous) (x := 0) (y := 1)
      rwa [γ.source, γ.target] at this
    rw [singularCoboundary_ofPath, singularCochainMap_singularCoboundary]
    refine (singularCoboundary_ofPath (fun y => c y.1) γ).trans ?_
    rw [h]
    abel

/-- For a locally path-connected space `X` the covering is regular: every element `g` of the group
has a covering transformation that raises the labels by `g`. -/
theorem exists_homeomorph [LocallyPathConnectedSpace X] (h : IsCocycleCover p a b) (g : G) :
    ∃ t : E ≃ₜ E, ∀ e, p (t e) = p e ∧ b (t e) = b e + g := by
  choose t ht hbt using fun (g : G) (e : E) => (h.bijOn (p e)).surjOn (Set.mem_univ (b e + g))
  have hinj {y z : E} (h1 : p y = p z) (h2 : b y = b z) : y = z := (h.bijOn (p z)).injOn h1 rfl h2
  have hc (g : G) : Continuous (t g) := by
    refine continuous_iff_continuousAt.mpr fun e => ?_
    obtain ⟨f, hf, hpf⟩ := h.isCoveringMap.isLocalHomeomorph e
    obtain ⟨f', hf', hpf'⟩ := h.isCoveringMap.isLocalHomeomorph (t g e)
    have he : p e ∈ f.target ∩ f'.target :=
      ⟨hpf ▸ f.map_source hf, (ht g e).symm.trans (congrFun hpf' _) ▸ f'.map_source hf'⟩
    obtain ⟨U, ⟨hU, hUc⟩, hUs⟩ := (path_connected_basis (p e)).mem_iff.mp
      ((f.open_target.inter f'.open_target).mem_nhds he)
    have key : ∀ᶠ y in 𝓝 e, f'.symm (p y) = t g y := by
      filter_upwards [f.open_source.mem_nhds hf, p.continuous.continuousAt.preimage_mem_nhds hU]
        with y hy hyU
      have hj := hUc.joinedIn (p e) (mem_of_mem_nhds hU) (p y) hyU
      let γ := hj.somePath
      have hγ (s) : γ s ∈ f.target ∩ f'.target := hUs (hj.somePath_mem s)
      let γ₁ : Path e y :=
        { toFun s := f.symm (γ s)
          continuous_toFun := f.continuousOn_symm.comp_continuous γ.continuous fun s => (hγ s).1
          source' := by rw [γ.source, hpf, f.left_inv hf]
          target' := by rw [γ.target, hpf, f.left_inv hy] }
      let γ₂ : Path (t g e) (f'.symm (p y)) :=
        { toFun s := f'.symm (γ s)
          continuous_toFun := f'.continuousOn_symm.comp_continuous γ.continuous fun s => (hγ s).2
          source' := by rw [γ.source, ← ht g e, hpf', f'.left_inv hf']
          target' := by rw [γ.target] }
      have hp₁ (s) : p (γ₁ s) = γ s := (congrFun hpf _).trans (f.right_inv (hγ s).1)
      have hp₂ (s) : p (γ₂ s) = γ s := (congrFun hpf' _).trans (f'.right_inv (hγ s).2)
      have hσ : SingularSimplex.ofPath (γ₁.map p.continuous) =
          SingularSimplex.ofPath (γ₂.map p.continuous) := SingularSimplex.ext_toMap fun s => by
        rw [SingularSimplex.toMap_ofPath, SingularSimplex.toMap_ofPath]
        exact (hp₁ _).trans (hp₂ _).symm
      have hb := (apply_ofPath h γ₁).symm.trans ((congrArg a hσ).trans (apply_ofPath h γ₂))
      have hpy : p (f'.symm (p y)) = p y := by rw [← γ₂.target, hp₂, γ.target]
      refine hinj (hpy.trans (ht g y).symm) ?_
      rw [hbt, sub_eq_iff_eq_add.mp hb.symm, hbt]
      abel
    refine ContinuousAt.congr ?_ key
    exact (f'.continuousAt_symm he.2).comp p.continuous.continuousAt
  exact
    ⟨{ toFun := t g
       invFun := t (-g)
       left_inv e := hinj ((ht _ _).trans (ht _ _)) (by rw [hbt, hbt, add_neg_cancel_right])
       right_inv e := hinj ((ht _ _).trans (ht _ _)) (by rw [hbt, hbt, neg_add_cancel_right])
       continuous_toFun := hc g
       continuous_invFun := hc (-g) }, fun e => ⟨ht g e, hbt g e⟩⟩

/-! ### The real line over the circle -/

/-- The real line with the integral parts as labels is the covering of a cocycle on the circle that
takes the value `1` on the path once around the circle. -/
theorem exists_isCocycleCover_circle : ∃ a : singularCochain UnitAddCircle ℤ 1,
    IsCocycleCover lineToCircle a (fun t => ⌊t⌋) ∧
      a (SingularSimplex.seg lineToCircle 0 1) = 1 := by
  obtain ⟨a, ha⟩ := exists_circleCochain
  refine ⟨a, ⟨isCoveringMap_lineToCircle, bijOn_floor_lineToCircle, funext fun σ => ?_⟩, ?_⟩
  · rw [← SingularSimplex.ofPath_edgePath σ, singularCoboundary_ofPath,
      SingularSimplex.ofPath_edgePath]
    exact ha (SingularSimplex.toMap σ)
  · refine (ha (SingularSimplex.affine ![0, 1])).trans ?_
    rw [SingularSimplex.affine_zero_one, SingularSimplex.affine_zero_one]
    simp

/-- The real line is not the covering space of the circle that belongs to the cocycle zero. -/
theorem not_isCocycleCover_circle_zero :
    ¬ IsCocycleCover lineToCircle (0 : singularCochain UnitAddCircle ℤ 1) (fun t => ⌊t⌋) :=
  not_isCocycleCover_zero

/-- The point is not a covering space of itself with a group of two elements. -/
theorem not_isCocycleCover_unit :
    ¬ IsCocycleCover (ContinuousMap.id Unit) (0 : singularCochain Unit (ZMod 2) 1) (fun _ => 0) :=
  fun h => absurd ((h.bijOn ()).surjOn (Set.mem_univ 1)) (by simp)

/-- The discrete space of two points is not a covering space of the space of two points with one
open point. -/
theorem not_isCocycleCover_bool : ¬ IsCocycleCover
    (⟨(· = true), continuous_of_discreteTopology⟩ : C(Bool, Prop))
      (0 : singularCochain Prop PUnit 1) (fun _ => 0) := by
  intro h
  have h1 := (h.isCoveringMap.isLocalHomeomorph.isOpenMap {false} (isOpen_discrete _)).mem_nhds
    (show False ∈ _ from ⟨false, rfl, by simp⟩)
  rw [nhds_false, Filter.mem_top] at h1
  obtain ⟨_, rfl, h2⟩ := h1 ▸ Set.mem_univ True
  simp at h2

end CocycleCoverSanity

end Published3

end
