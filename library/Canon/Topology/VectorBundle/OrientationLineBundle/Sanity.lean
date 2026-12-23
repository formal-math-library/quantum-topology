import Canon.Topology.VectorBundle.OrientationLineBundle
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.Orientation
import Mathlib.Topology.VectorBundle.Constructions

/-!
# Tests for `Bundle.orientationLineBundle`

The action of invertible matrices on bases, the orientation line of a vector space (dimension,
values on bases, Mathlib's orientations), real vector bundles (Mathlib's bundles, tangent
bundles, a bundle whose rank is not constant, a family that is not a bundle), the charts,
transition functions and degree of the orientation line bundle, and its fibres read in the
charts of its atlas: each is a line, its elements follow the sign rule, the functions that do
not see the orientation are not in it, and the charts of two opposite frames of the trivial
line bundle are opposite.
-/

namespace OrientationLineBundleSanity

open Bundle Topology

section Action

variable {ι R M : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [AddCommGroup M] [Module R M]

/-- The basis `b.rightGL A` is the basis whose matrix in the basis `b` is `A`. -/
theorem rightGL_eq_iff (b b' : Module.Basis ι R M) (A : GL ι R) :
    b.rightGL A = b' ↔ (A : Matrix ι ι R) = b.toMatrix b' := by
  constructor
  · rintro rfl
    exact (b.toMatrix_rightGL A).symm
  · intro h
    refine Module.Basis.eq_of_apply_eq fun j => ?_
    rw [Module.Basis.rightGL_apply, h]
    exact b.sum_toMatrix_smul_self b' j

/-- The identity matrix fixes every basis. -/
theorem rightGL_one (b : Module.Basis ι R M) : b.rightGL 1 = b :=
  (rightGL_eq_iff b b 1).2 (by simp)

/-- The matrices act on the right: acting by `A` and then by `A'` is acting by `A * A'`. -/
theorem rightGL_mul (b : Module.Basis ι R M) (A A' : GL ι R) :
    b.rightGL (A * A') = (b.rightGL A).rightGL A' :=
  (rightGL_eq_iff _ _ _).2 <| by
    rw [← Module.Basis.toMatrix_mul_toMatrix b (b.rightGL A), Module.Basis.toMatrix_rightGL,
      Module.Basis.toMatrix_rightGL, Units.val_mul]

/-- The bases form a torsor: any basis is carried to any other by exactly one matrix. -/
theorem existsUnique_rightGL_eq (b b' : Module.Basis ι R M) : ∃! A : GL ι R, b.rightGL A = b' := by
  obtain ⟨A, hA⟩ := b.exists_rightGL_eq b'
  exact ⟨A, hA, fun A' hA' => Units.ext
    (((rightGL_eq_iff b b' A').1 hA').trans ((rightGL_eq_iff b b' A).1 hA).symm)⟩

end Action

section Line

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The orientation line of a finite-dimensional space is one-dimensional. -/
theorem finrank_orientationLine [FiniteDimensional ℝ V] :
    Module.finrank ℝ (Module.orientationLine V) = 1 :=
  Module.orientationLine.finrank_eq_one

/-- An element of the orientation line changes by the sign of the determinant of the change of
basis. -/
theorem orientationLine_apply_eq_sign_det_mul (f : Module.orientationLine V)
    (b b' : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V) :
    f.1 b' = Real.sign (b.det b') * f.1 b :=
  Module.orientationLine.apply_eq f b b'

/-- Exchanging two vectors of a basis changes the sign. -/
theorem orientationLine_apply_reindex_swap (f : Module.orientationLine V)
    (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V) {i j : Fin (Module.finrank ℝ V)}
    (hij : i ≠ j) : f.1 (b.reindex (Equiv.swap i j)) = -f.1 b := by
  have h : b.det (b.reindex (Equiv.swap i j)) = -1 := by
    have h₁ : ⇑(b.reindex (Equiv.swap i j)) = ⇑b ∘ ⇑(Equiv.swap i j) := by
      funext k
      simp
    rw [h₁, AlternatingMap.map_perm, Equiv.Perm.sign_swap hij, b.det_self]
    simp
  rw [Module.orientationLine.apply_eq f b, h, Real.sign_neg, Real.sign_one, neg_one_mul]

/-- Rescaling the vectors of a basis changes the value by the sign of the product of the
factors; positive factors do not change it. -/
theorem orientationLine_apply_unitsSMul (f : Module.orientationLine V)
    (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V) (w : Fin (Module.finrank ℝ V) → ℝˣ) :
    f.1 (b.unitsSMul w) = Real.sign (∏ i, (w i : ℝ)) * f.1 b := by
  rw [Module.orientationLine.apply_eq f b, Module.Basis.det_unitsSMul_self]

/-- A nonzero element of the orientation line takes the same value on two bases exactly when
they define the same orientation, in Mathlib's sense. -/
theorem orientationLine_apply_eq_iff_orientation_eq {f : Module.orientationLine V} (hf : f ≠ 0)
    (b b' : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V) :
    f.1 b' = f.1 b ↔ b.orientation = b'.orientation := by
  have hb : f.1 b ≠ 0 := fun h => hf <| by
    rw [← Module.orientationLine.ofValue_apply_eq b f, h]
    exact Subtype.ext (funext fun b' => mul_zero _)
  rw [Module.Basis.orientation_eq_iff_det_pos, Module.orientationLine.apply_eq f b b']
  have hne : b.det b' ≠ 0 := (b.isUnit_det b').ne_zero
  rcases hne.lt_or_gt with h | h
  · rw [Real.sign_of_neg h]
    refine ⟨fun h' => absurd h' fun h'' => hb ?_, fun h' => absurd h h'.not_gt⟩
    linarith
  · rw [Real.sign_of_pos h, one_mul]
    exact ⟨fun _ => h, fun _ => rfl⟩

/-- Over the zero space, whose only basis is the empty one, every function on the bases lies
in the orientation line. -/
theorem orientationLine_eq_top_of_subsingleton [Subsingleton V] :
    Module.orientationLine V = ⊤ := by
  have : IsEmpty (Fin (Module.finrank ℝ V)) := by
    rw [Module.finrank_zero_of_subsingleton]
    infer_instance
  refine eq_top_iff.2 fun f _ => Module.mem_orientationLine_iff.2 fun b b' => ?_
  rw [Module.Basis.det_isEmpty, AlternatingMap.constOfIsEmpty_apply, Function.const_apply,
    Real.sign_one, one_mul,
    Module.Basis.eq_of_apply_eq (b₁ := b') (b₂ := b) fun i => isEmptyElim i]

/-- On the line `ℝ`, replacing the basis vector by its opposite changes the sign. -/
theorem orientationLine_real_apply_neg (f : Module.orientationLine ℝ)
    (b : Module.Basis (Fin (Module.finrank ℝ ℝ)) ℝ ℝ) :
    f.1 (b.unitsSMul fun _ => -1) = -f.1 b := by
  have h : ((-1 : ℝˣ) : ℝ) ^ Module.finrank ℝ ℝ = -1 := by
    rw [Module.finrank_self, pow_one, Units.val_neg, Units.val_one]
  rw [orientationLine_apply_unitsSMul, Finset.prod_const, Finset.card_univ, Fintype.card_fin, h,
    Real.sign_neg, Real.sign_one, neg_one_mul]

/-- On the line `ℝ`, doubling the basis vector changes nothing. -/
theorem orientationLine_real_apply_two (f : Module.orientationLine ℝ)
    (b : Module.Basis (Fin (Module.finrank ℝ ℝ)) ℝ ℝ) :
    f.1 (b.unitsSMul fun _ => Units.mk0 2 two_ne_zero) = f.1 b := by
  have h : ((Units.mk0 2 two_ne_zero : ℝˣ) : ℝ) ^ Module.finrank ℝ ℝ = 2 := by
    rw [Module.finrank_self, pow_one, Units.val_mk0]
  rw [orientationLine_apply_unitsSMul, Finset.prod_const, Finset.card_univ, Fintype.card_fin, h,
    Real.sign_of_pos two_pos, one_mul]

/-- The constant function `1` on the bases of `ℝ` is not in the orientation line. -/
theorem const_one_notMem_orientationLine_real :
    (fun _ : Module.Basis (Fin (Module.finrank ℝ ℝ)) ℝ ℝ => (1 : ℝ)) ∉ Module.orientationLine ℝ :=
  fun h => by
    have h' := orientationLine_real_apply_neg ⟨_, h⟩ (Module.finBasis ℝ ℝ)
    norm_num at h'

end Line

section Bundles

variable {B : Type*} [TopologicalSpace B]

/-- A trivial bundle with finite-dimensional fibre is a real vector bundle. -/
theorem isRealVectorBundle_trivial (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] : IsRealVectorBundle F (Bundle.Trivial B F) :=
  isRealVectorBundle_of_vectorBundle F _

/-- The tangent bundle of a manifold modelled on a finite-dimensional space is a real vector
bundle. -/
theorem isRealVectorBundle_tangentSpace {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] :
    IsRealVectorBundle E (TangentSpace I : M → Type _) :=
  isRealVectorBundle_of_vectorBundle E _

/-- The subspaces of `ℝ` that are everything over `0` and zero elsewhere. -/
noncomputable def skyscraperSubmodule (x : ℝ) : Submodule ℝ ℝ :=
  if x = 0 then ⊤ else ⊥

/-- The family over the real line whose fibre is `ℝ` over `0` and zero elsewhere. -/
abbrev skyscraper (x : ℝ) : Type :=
  ↥(skyscraperSubmodule x)

/-- A family whose rank jumps is not a real vector bundle, whatever the topology of its total
space. -/
theorem not_isRealVectorBundle_skyscraper (F : Type*)
    [TopologicalSpace (TotalSpace F skyscraper)] : ¬ IsRealVectorBundle F skyscraper := fun hV => by
  have h := hV.isLocallyConstant_finrank.apply_eq_of_preconnectedSpace 0 1
  have h₀ : skyscraperSubmodule 0 = ⊤ := if_pos rfl
  have h₁ : skyscraperSubmodule 1 = ⊥ := if_neg one_ne_zero
  have h₀' : Module.finrank ℝ (skyscraper 0) = 1 :=
    (congrArg (fun p : Submodule ℝ ℝ => Module.finrank ℝ ↥p) h₀).trans
      ((finrank_top ℝ ℝ).trans (Module.finrank_self ℝ))
  have h₁' : Module.finrank ℝ (skyscraper 1) = 0 :=
    (congrArg (fun p : Submodule ℝ ℝ => Module.finrank ℝ ↥p) h₁).trans (finrank_bot ℝ ℝ)
  rw [h₀', h₁'] at h
  norm_num at h

variable {F : Type*} {V : B → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)]

/-- The fibres of the orientation line bundle are one-dimensional. -/
theorem finrank_orientationLine_fiber (hV : IsRealVectorBundle F V) (x : B) :
    Module.finrank ℝ (Module.orientationLine (V x)) = 1 :=
  haveI := hV.finiteDimensional x
  Module.orientationLine.finrank_eq_one

/-- Over the base set of a linear chart of rank `n`, the orientation line bundle has degree
`n`. -/
theorem orientationLineBundle_degree_eq (hV : IsRealVectorBundle F V) {n : ℕ}
    {e : Trivialization (Fin n → ℝ) (π F V)} (he : IsLinearChart F V e) {x : B}
    (hx : x ∈ e.baseSet) : (orientationLineBundle hV).2 x = n :=
  congrArg Nat.cast (he.finrank_eq hx)

/-- The chart of a linear chart belongs to the atlas of the orientation line bundle. -/
theorem orientationChart_mem_atlas (hV : IsRealVectorBundle F V) {n : ℕ}
    {e : Trivialization (Fin n → ℝ) (π F V)} (he : IsLinearChart F V e) :
    he.orientationChart ∈ (orientationLineBundle hV).1.1.pretrivializationAtlas :=
  ⟨n, e, he, rfl⟩

/-- Every chart of the atlas of the orientation line bundle comes from a linear chart. -/
theorem exists_eq_orientationChart_of_mem_atlas (hV : IsRealVectorBundle F V)
    {P : Pretrivialization ℝ (π ℝ fun x : B => Module.orientationLine (V x))}
    (hP : P ∈ (orientationLineBundle hV).1.1.pretrivializationAtlas) :
    ∃ (n : ℕ) (e : Trivialization (Fin n → ℝ) (π F V)) (he : IsLinearChart F V e),
      P = he.orientationChart :=
  hP

variable {n : ℕ} {e e' : Trivialization (Fin n → ℝ) (π F V)}

/-- The chart of the orientation lines lives over the base set of the linear chart. -/
theorem orientationChart_baseSet (he : IsLinearChart F V e) :
    he.orientationChart.baseSet = e.baseSet :=
  rfl

/-- The coordinates of a vector in the frame of a linear chart are its chart coordinates. -/
theorem frameAt_repr (he : IsLinearChart F V e) {x : B} (hx : x ∈ e.baseSet) (v : V x)
    (i : Fin n) :
    (he.frameAt hx).repr v (finCongr (he.finrank_eq hx).symm i) = (e ⟨x, v⟩).2 i := by
  simp [IsLinearChart.frameAt, IsLinearChart.equivAt_apply]

/-- The change matrix of two linear charts is the matrix of the change of coordinates. -/
theorem changeMatrix_mulVec (he : IsLinearChart F V e) (he' : IsLinearChart F V e') {x : B}
    (hx : x ∈ e.baseSet) (hx' : x ∈ e'.baseSet) (w : Fin n → ℝ) :
    (IsLinearChart.changeMatrix e e' x).mulVec w =
      (e (e'.toOpenPartialHomeomorph.symm (x, w))).2 := by
  have h : IsLinearChart.changeMatrix e e' x = LinearMap.toMatrix'
      ((he'.equivAt hx').symm.trans (he.equivAt hx)).toLinearMap := by
    ext i j
    rw [LinearMap.toMatrix'_apply, IsLinearChart.changeMatrix, ← he'.mk_equivAt_symm hx']
    have hs : Pi.single j (1 : ℝ) = fun j' => if j' = j then (1 : ℝ) else 0 :=
      funext fun j' => Pi.single_apply j 1 j'
    rw [hs]
    rfl
  rw [h, LinearMap.toMatrix'_mulVec, ← he'.mk_equivAt_symm hx']
  rfl

/-- Two charts of the orientation lines differ by the sign of the determinant of the change
of coordinates of the linear charts. -/
theorem orientationChart_snd_eq_sign_det_changeMatrix_mul (he : IsLinearChart F V e)
    (he' : IsLinearChart F V e') {x : B} (hx : x ∈ e.baseSet) (hx' : x ∈ e'.baseSet)
    (f : Module.orientationLine (V x)) :
    (he'.orientationChart ⟨x, f⟩).2 =
      Real.sign (IsLinearChart.changeMatrix e e' x).det * (he.orientationChart ⟨x, f⟩).2 := by
  rw [he.orientationChart_eq_transitionSign_mul he' hx hx' f,
    IsLinearChart.transitionSign_of_mem he he' hx hx', IsLinearChart.det_frameAt]

/-- The orientation line bundle is flat with transition functions `1` or `-1`: near a point of
the overlap of two charts of its atlas, the charts agree or are opposite. -/
theorem orientationLineBundle_flat_sign (hV : IsRealVectorBundle F V)
    {P P' : Pretrivialization ℝ (π ℝ fun x : B => Module.orientationLine (V x))}
    (hP : P ∈ (orientationLineBundle hV).1.1.pretrivializationAtlas)
    (hP' : P' ∈ (orientationLineBundle hV).1.1.pretrivializationAtlas) {x : B}
    (hx : x ∈ P.baseSet ∩ P'.baseSet) :
    ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ ∀ᶠ y in 𝓝 x, ∀ f : Module.orientationLine (V y),
      (P' ⟨y, f⟩).2 = c * (P ⟨y, f⟩).2 := by
  obtain ⟨m, t, ht, rfl⟩ := hP
  obtain ⟨m', t', ht', rfl⟩ := hP'
  refine ⟨IsLinearChart.transitionSign ht ht' x, ?_, ?_⟩
  · rw [IsLinearChart.transitionSign_of_mem ht ht' hx.1 hx.2]
    exact (Real.sign_apply_eq_of_ne_zero _ ((ht.frameAt hx.1).isUnit_det _).ne_zero).symm
  · have hopen : IsOpen (t.baseSet ∩ t'.baseSet) := t.open_baseSet.inter t'.open_baseSet
    filter_upwards [hopen.mem_nhds hx, IsLinearChart.eventually_transitionSign_eq ht ht' hx]
      with y hy hy' f
    rw [← hy']
    exact IsLinearChart.orientationChart_eq_transitionSign_mul ht ht' hy.1 hy.2 f

/-- The atlas of the orientation line bundle makes the orientation lines of the fibres a
vector bundle with fibre `ℝ`. -/
theorem orientationLineBundle_vectorBundle (hV : IsRealVectorBundle F V) :
    letI := (orientationLineBundle hV).1.1.totalSpaceTopology
    letI := (orientationLineBundle hV).1.1.toFiberBundle
    VectorBundle ℝ ℝ fun x : B => Module.orientationLine (V x) :=
  (orientationLineBundle hV).1.1.toVectorBundle

end Bundles

section Flat

variable {B : Type*} [TopologicalSpace B]

/-- A prebundle of real lines is flat exactly when any two charts of its atlas differ on their
overlap by a locally constant function. -/
theorem isFlatLinePrebundle_iff {L : B → Type*} [∀ x, AddCommGroup (L x)] [∀ x, Module ℝ (L x)]
    [∀ x, TopologicalSpace (L x)] (a : VectorPrebundle ℝ ℝ L) :
    IsFlatLinePrebundle a ↔ ∀ e ∈ a.pretrivializationAtlas, ∀ e' ∈ a.pretrivializationAtlas,
      ∃ g : B → ℝ, (∀ x ∈ e.baseSet ∩ e'.baseSet, ∀ᶠ y in 𝓝 x, g y = g x) ∧
        ∀ y ∈ e.baseSet ∩ e'.baseSet, ∀ v : L y, (e' ⟨y, v⟩).2 = g y * (e ⟨y, v⟩).2 := by
  constructor
  · intro h e he e' he'
    have key : ∀ x ∈ e.baseSet ∩ e'.baseSet, ∀ c : ℝ,
        (∀ v : L x, (e' ⟨x, v⟩).2 = c * (e ⟨x, v⟩).2) → (e' ⟨x, e.symm x 1⟩).2 = c := by
      intro x hx c hc
      rw [hc, e.apply_mk_symm hx.1, mul_one]
    refine ⟨fun y => (e' ⟨y, e.symm y 1⟩).2, fun x hx => ?_, fun y hy v => ?_⟩
    · obtain ⟨c, hc⟩ := h e he e' he' x hx
      have hopen : IsOpen (e.baseSet ∩ e'.baseSet) := e.open_baseSet.inter e'.open_baseSet
      filter_upwards [hc, hopen.mem_nhds hx] with y hy hy'
      show (e' ⟨y, e.symm y 1⟩).2 = (e' ⟨x, e.symm x 1⟩).2
      rw [key y hy' c hy, key x hx c hc.self_of_nhds]
    · obtain ⟨c, hc⟩ := h e he e' he' y hy
      show _ = (e' ⟨y, e.symm y 1⟩).2 * _
      rw [key y hy c hc.self_of_nhds]
      exact hc.self_of_nhds v
  · intro h e he e' he' x hx
    obtain ⟨g, hg, hg'⟩ := h e he e' he'
    have hopen : IsOpen (e.baseSet ∩ e'.baseSet) := e.open_baseSet.inter e'.open_baseSet
    refine ⟨g x, ?_⟩
    filter_upwards [hg x hx, hopen.mem_nhds hx] with y hy hy' v
    rw [← hy]
    exact hg' y hy' v

variable {F : Type*} {V : B → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)]

/-- The prebundle of the orientation line bundle is flat. -/
theorem orientationLineBundle_isFlatLinePrebundle (hV : IsRealVectorBundle F V) :
    IsFlatLinePrebundle (orientationLineBundle hV).1.1 :=
  (orientationLineBundle hV).1.2

/-- The topology of the total space of the orientation lines is determined by the atlas: a
prebundle with the same atlas, whatever chart it prefers at each point, gives the same
topology. -/
theorem totalSpaceTopology_eq_of_atlas_eq (hV : IsRealVectorBundle F V)
    (a : VectorPrebundle ℝ ℝ fun x : B => Module.orientationLine (V x))
    (h : a.pretrivializationAtlas = (orientationLineBundle hV).1.1.pretrivializationAtlas) :
    a.totalSpaceTopology = (orientationLineBundle hV).1.1.totalSpaceTopology := by
  show (⨆ (e : Pretrivialization ℝ (π ℝ fun x : B => Module.orientationLine (V x)))
      (_ : e ∈ a.pretrivializationAtlas), _) = ⨆ (e : Pretrivialization ℝ
        (π ℝ fun x : B => Module.orientationLine (V x)))
      (_ : e ∈ (orientationLineBundle hV).1.1.pretrivializationAtlas), _
  rw [h]

end Flat

section Step

/-- The subspaces of `ℝ` that are everything over `true` and zero over `false`. -/
noncomputable def stepSubmodule (b : Bool) : Submodule ℝ ℝ :=
  if b = true then ⊤ else ⊥

/-- The family over the discrete two-point space whose fibre is `ℝ` over `true` and zero over
`false`. -/
abbrev step (b : Bool) : Type :=
  ↥(stepSubmodule b)

/-- The total space of `step` as a subspace of `Bool × ℝ`. -/
instance stepTopology : TopologicalSpace (TotalSpace Unit step) :=
  TopologicalSpace.induced (fun p => (p.1, (p.2 : ℝ))) inferInstance

theorem isInducing_stepIncl :
    IsInducing fun p : TotalSpace Unit step => (p.1, (p.2 : ℝ)) :=
  ⟨rfl⟩

/-- The chart of `step` over the point `true`, with fibre `ℝ¹`. -/
noncomputable def stepChartTrue : Trivialization (Fin 1 → ℝ) (π Unit step) where
  toFun p := (p.1, fun _ => (p.2 : ℝ))
  invFun q := ⟨q.1, if h : q.1 = true then ⟨q.2 0, by
    rw [stepSubmodule, if_pos h]
    exact Submodule.mem_top⟩ else 0⟩
  source := π Unit step ⁻¹' {true}
  target := {true} ×ˢ Set.univ
  map_source' _ h := ⟨h, Set.mem_univ _⟩
  map_target' _ h := h.1
  left_inv' := fun ⟨b, v⟩ h => by
    have hb : b = true := h
    simp only [dif_pos hb]
  right_inv' := fun ⟨b, w⟩ h => by
    have hb : b = true := h.1
    simp only [dif_pos hb]
    exact Prod.ext rfl (funext fun i => congrArg w (Subsingleton.elim 0 i))
  open_source := (isOpen_discrete _).preimage
    (continuous_fst.comp isInducing_stepIncl.continuous)
  open_target := (isOpen_discrete _).prod isOpen_univ
  continuousOn_toFun := Continuous.continuousOn <|
    (continuous_fst.prodMk (continuous_pi fun _ => continuous_snd)).comp
      isInducing_stepIncl.continuous
  continuousOn_invFun := isInducing_stepIncl.continuousOn_iff.2 <|
    ContinuousOn.congr (f := fun q : Bool × (Fin 1 → ℝ) => (q.1, q.2 0))
      (Continuous.continuousOn (by fun_prop)) fun q hq => by
        have hb : q.1 = true := hq.1
        simp only [Function.comp_apply, dif_pos hb]
  baseSet := {true}
  open_baseSet := isOpen_discrete _
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

/-- The chart of `step` over the point `false`, with fibre `ℝ⁰`. -/
noncomputable def stepChartFalse : Trivialization (Fin 0 → ℝ) (π Unit step) where
  toFun p := (p.1, 0)
  invFun q := ⟨q.1, 0⟩
  source := π Unit step ⁻¹' {false}
  target := {false} ×ˢ Set.univ
  map_source' _ h := ⟨h, Set.mem_univ _⟩
  map_target' _ h := h.1
  left_inv' := fun ⟨b, v⟩ h => by
    have hb : b = false := h
    subst hb
    obtain ⟨t, ht⟩ := v
    have ht' : t ∈ (⊥ : Submodule ℝ ℝ) := by
      rwa [show stepSubmodule false = ⊥ from if_neg Bool.false_ne_true] at ht
    exact congrArg (TotalSpace.mk false) (Subtype.ext ((Submodule.mem_bot ℝ).1 ht').symm)
  right_inv' := fun ⟨b, w⟩ _ => Prod.ext rfl (Subsingleton.elim _ _)
  open_source := (isOpen_discrete _).preimage
    (continuous_fst.comp isInducing_stepIncl.continuous)
  open_target := (isOpen_discrete _).prod isOpen_univ
  continuousOn_toFun := Continuous.continuousOn <|
    (continuous_fst.comp isInducing_stepIncl.continuous).prodMk continuous_const
  continuousOn_invFun := Continuous.continuousOn <|
    isInducing_stepIncl.continuous_iff.2 (continuous_fst.prodMk continuous_const)
  baseSet := {false}
  open_baseSet := isOpen_discrete _
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

/-- The family `step`, whose rank is `1` at `true` and `0` at `false`, is a real vector
bundle. -/
theorem isRealVectorBundle_step : IsRealVectorBundle Unit step := fun b => by
  cases b
  · exact ⟨0, stepChartFalse, rfl, fun _ _ => ⟨fun _ _ => (add_zero _).symm,
      fun _ _ => (smul_zero _).symm⟩⟩
  · exact ⟨1, stepChartTrue, rfl, fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩

/-- The orientation line bundle of `step` has degree `1` at `true` and `0` at `false`: its
degree is not constant. -/
theorem orientationLineBundle_step_degree :
    (orientationLineBundle isRealVectorBundle_step).2 true = 1 ∧
      (orientationLineBundle isRealVectorBundle_step).2 false = 0 := by
  have h₁ : IsLinearChart Unit step stepChartTrue :=
    fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have h₀ : IsLinearChart Unit step stepChartFalse :=
    fun _ _ => ⟨fun _ _ => (add_zero _).symm, fun _ _ => (smul_zero _).symm⟩
  exact ⟨congrArg Nat.cast (h₁.finrank_eq (x := true) rfl),
    congrArg Nat.cast (h₀.finrank_eq (x := false) rfl)⟩

end Step

section VectorBundle

variable {B : Type*} [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- For a vector bundle in Mathlib's sense, the degree of the orientation line bundle is the
dimension of the model fibre. -/
theorem orientationLineBundle_degree_of_vectorBundle (V : B → Type*) [∀ x, AddCommGroup (V x)]
    [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] (x : B) :
    (orientationLineBundle (isRealVectorBundle_of_vectorBundle F V)).2 x = Module.finrank ℝ F :=
  orientationLineBundle_degree_eq _ (isLinearChart_transFiberHomeomorph (trivializationAt F V x))
    (mem_baseSet_trivializationAt F V x)

/-- The orientation line bundle of the trivial bundle of rank `n` has degree `n`. -/
theorem orientationLineBundle_trivial_degree (n : ℕ) (x : B) :
    (orientationLineBundle (isRealVectorBundle_of_vectorBundle (Fin n → ℝ)
      (Bundle.Trivial B (Fin n → ℝ)))).2 x = n := by
  rw [orientationLineBundle_degree_of_vectorBundle, Module.finrank_fin_fun]

/-- The orientation line bundle of the tangent bundle of a manifold has degree the dimension
of the model space. -/
theorem orientationLineBundle_tangentSpace_degree {H M : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ F H) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (x : M) :
    (orientationLineBundle (isRealVectorBundle_of_vectorBundle F
      (TangentSpace I : M → Type _))).2 x = Module.finrank ℝ F :=
  orientationLineBundle_degree_of_vectorBundle F _ x

/-- The orientation line bundle of a trivial bundle has a chart over the whole base. -/
theorem orientationLineBundle_trivial_exists_chart_univ :
    ∃ P ∈ (orientationLineBundle (isRealVectorBundle_of_vectorBundle F
      (Bundle.Trivial B F))).1.1.pretrivializationAtlas, P.baseSet = Set.univ :=
  haveI : MemTrivializationAtlas (Bundle.Trivial.trivialization B F) := ⟨Set.mem_singleton _⟩
  ⟨_, orientationChart_mem_atlas _
    (isLinearChart_transFiberHomeomorph (Bundle.Trivial.trivialization B F)), rfl⟩

end VectorBundle

section Fibre

variable {B : Type*} [TopologicalSpace B] {F : Type*} {V : B → Type*} [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)]

/-- The fibre of the orientation line bundle over a point is a real line: it has dimension one,
and the coordinate of a chart of the atlas around the point is a linear isomorphism of the fibre
with `ℝ`. -/
theorem orientationLineBundle_fiber_line (hV : IsRealVectorBundle F V)
    {P : Pretrivialization ℝ (π ℝ fun x : B => Module.orientationLine (V x))}
    (hP : P ∈ (orientationLineBundle hV).1.1.pretrivializationAtlas) {x : B}
    (hx : x ∈ P.baseSet) :
    Module.finrank ℝ (Module.orientationLine (V x)) = 1 ∧
      ∃ φ : Module.orientationLine (V x) ≃ₗ[ℝ] ℝ, ∀ f, φ f = (P ⟨x, f⟩).2 := by
  obtain ⟨n, e, he, rfl⟩ := hP
  exact ⟨finrank_orientationLine_fiber hV x,
    Module.orientationLine.evalEquiv (he.frameAt hx), fun f =>
      (congrArg Prod.snd (IsLinearChart.orientationChart_apply he hx f)).symm⟩

/-- The sign rule of the fibres, read in a chart of the atlas: the chart has a frame `b` of the
fibre of `V` such that an element `f` of the orientation line takes the value
`sign (det A) * t` on the basis `b · A`, for `t` the coordinate of `f` in the chart and `A` any
invertible matrix; on the frame itself the value is the coordinate. -/
theorem orientationLineBundle_chart_sign_rule (hV : IsRealVectorBundle F V)
    {P : Pretrivialization ℝ (π ℝ fun x : B => Module.orientationLine (V x))}
    (hP : P ∈ (orientationLineBundle hV).1.1.pretrivializationAtlas) {x : B}
    (hx : x ∈ P.baseSet) :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ (V x))) ℝ (V x),
      ∀ f : Module.orientationLine (V x), f.1 b = (P ⟨x, f⟩).2 ∧
        ∀ A : GL (Fin (Module.finrank ℝ (V x))) ℝ,
          f.1 (b.rightGL A) =
            Real.sign (A : Matrix (Fin (Module.finrank ℝ (V x)))
              (Fin (Module.finrank ℝ (V x))) ℝ).det * (P ⟨x, f⟩).2 := by
  obtain ⟨n, e, he, rfl⟩ := hP
  have h : ∀ f : Module.orientationLine (V x),
      (he.orientationChart ⟨x, f⟩).2 = f.1 (he.frameAt hx) := fun f =>
    congrArg Prod.snd (IsLinearChart.orientationChart_apply he hx f)
  exact ⟨he.frameAt hx, fun f => ⟨(h f).symm, fun A => by rw [h f]; exact f.2 _ A⟩⟩

/-- In a chart of the atlas, the value of an element of the fibre on any basis `b'` is its
coordinate times the sign of the determinant of `b'` in the frame of the chart. -/
theorem orientationLineBundle_chart_sign_det (hV : IsRealVectorBundle F V)
    {P : Pretrivialization ℝ (π ℝ fun x : B => Module.orientationLine (V x))}
    (hP : P ∈ (orientationLineBundle hV).1.1.pretrivializationAtlas) {x : B}
    (hx : x ∈ P.baseSet) :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ (V x))) ℝ (V x),
      ∀ (f : Module.orientationLine (V x))
        (b' : Module.Basis (Fin (Module.finrank ℝ (V x))) ℝ (V x)),
        f.1 b' = Real.sign (b.det b') * (P ⟨x, f⟩).2 := by
  obtain ⟨n, e, he, rfl⟩ := hP
  refine ⟨he.frameAt hx, fun f b' => ?_⟩
  rw [congrArg Prod.snd (IsLinearChart.orientationChart_apply he hx f)]
  exact Module.orientationLine.apply_eq f _ b'

/-- The functions on the bases that do not see the orientation are not in the fibre: over a
point where `V` has positive rank, an element of the fibre that takes the same value on all
bases has coordinate zero in every chart around the point. -/
theorem orientationLineBundle_chart_eq_zero_of_invariant (hV : IsRealVectorBundle F V)
    {P : Pretrivialization ℝ (π ℝ fun x : B => Module.orientationLine (V x))}
    (hP : P ∈ (orientationLineBundle hV).1.1.pretrivializationAtlas) {x : B}
    (hx : x ∈ P.baseSet) (hr : 0 < Module.finrank ℝ (V x)) (f : Module.orientationLine (V x))
    (hf : ∀ b b' : Module.Basis (Fin (Module.finrank ℝ (V x))) ℝ (V x), f.1 b = f.1 b') :
    (P ⟨x, f⟩).2 = 0 := by
  obtain ⟨n, e, he, rfl⟩ := hP
  rw [congrArg Prod.snd (IsLinearChart.orientationChart_apply he hx f)]
  have h := orientationLine_apply_unitsSMul f (he.frameAt hx)
    (Function.update (fun _ => 1) ⟨0, hr⟩ (-1))
  rw [← hf (he.frameAt hx)] at h
  have hprod : ∏ i, ((Function.update (fun _ => (1 : ℝˣ)) (⟨0, hr⟩ : Fin _) (-1) i : ℝˣ) : ℝ)
      = -1 := by
    rw [Finset.prod_eq_single (⟨0, hr⟩ : Fin (Module.finrank ℝ (V x)))]
    · simp
    · intro i _ hi
      simp [Function.update_of_ne hi]
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  rw [hprod, Real.sign_neg, Real.sign_one, neg_one_mul] at h
  linarith

/-- Two bases of a fibre of `V` define the same orientation, in Mathlib's sense, exactly when
an element of the fibre of the orientation line bundle whose coordinate in a chart is not zero
takes the same value on them. -/
theorem orientationLineBundle_apply_eq_iff_orientation_eq (hV : IsRealVectorBundle F V)
    {P : Pretrivialization ℝ (π ℝ fun x : B => Module.orientationLine (V x))}
    (hP : P ∈ (orientationLineBundle hV).1.1.pretrivializationAtlas) {x : B}
    (hx : x ∈ P.baseSet) {f : Module.orientationLine (V x)} (hf : (P ⟨x, f⟩).2 ≠ 0)
    (b b' : Module.Basis (Fin (Module.finrank ℝ (V x))) ℝ (V x)) :
    f.1 b' = f.1 b ↔ b.orientation = b'.orientation := by
  obtain ⟨n, e, he, rfl⟩ := hP
  refine orientationLine_apply_eq_iff_orientation_eq (fun h0 => hf ?_) b b'
  rw [congrArg Prod.snd (IsLinearChart.orientationChart_apply he hx f), h0]
  rfl

/-- Reversing the frame of a chart: if `e` is a linear chart of rank `n`, then `-e` (the chart
`e` followed by `w ↦ -w`) is a linear chart too, the chart of the orientation lines that it
gives belongs to the atlas of the orientation line bundle, and its coordinate is `(-1) ^ n`
times the coordinate of the chart given by `e`: the opposite one in odd rank, the same one in
even rank. -/
theorem orientationLineBundle_chart_neg (hV : IsRealVectorBundle F V) {n : ℕ}
    {e : Trivialization (Fin n → ℝ) (π F V)} (he : IsLinearChart F V e) :
    ∃ he' : IsLinearChart F V (e.transFiberHomeomorph (Homeomorph.neg (Fin n → ℝ))),
      he'.orientationChart ∈ (orientationLineBundle hV).1.1.pretrivializationAtlas ∧
        ∀ x ∈ e.baseSet, ∀ f : Module.orientationLine (V x),
          (he'.orientationChart ⟨x, f⟩).2 = (-1) ^ n * (he.orientationChart ⟨x, f⟩).2 := by
  have he' : IsLinearChart F V (e.transFiberHomeomorph (Homeomorph.neg (Fin n → ℝ))) :=
    fun x hx => ⟨fun v w => by
      show -(e ⟨x, v + w⟩).2 = -(e ⟨x, v⟩).2 + -(e ⟨x, w⟩).2
      rw [(he x hx).map_add, neg_add], fun c v => by
      show -(e ⟨x, c • v⟩).2 = c • -(e ⟨x, v⟩).2
      rw [(he x hx).map_smul, smul_neg]⟩
  refine ⟨he', orientationChart_mem_atlas hV he', fun x hx f => ?_⟩
  have hx' : x ∈ (e.transFiberHomeomorph (Homeomorph.neg (Fin n → ℝ))).baseSet := hx
  have hM : IsLinearChart.changeMatrix e (e.transFiberHomeomorph (Homeomorph.neg (Fin n → ℝ))) x
      = -1 := by
    ext i j
    have h : (e.transFiberHomeomorph (Homeomorph.neg (Fin n → ℝ))).toOpenPartialHomeomorph.symm
        (x, Pi.single j 1) = e.toOpenPartialHomeomorph.symm (x, -Pi.single j 1) := rfl
    rw [IsLinearChart.changeMatrix, h, e.apply_symm_apply' hx, Matrix.neg_apply,
      Matrix.one_apply]
    show (-(Pi.single j 1 : Fin n → ℝ)) i = _
    rw [Pi.neg_apply, Pi.single_apply]
  rw [orientationChart_snd_eq_sign_det_changeMatrix_mul he he' hx hx' f, hM, Matrix.det_neg,
    Matrix.det_one, mul_one, Fintype.card_fin]
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow, Real.sign_one]
  · rw [h.neg_one_pow, Real.sign_neg, Real.sign_one]

/-- On the trivial line bundle the sign is seen: its orientation line bundle has two charts
over the whole base, those of the frames `1` and `-1`, and the coordinates of every element of
a fibre in the two charts are opposite. -/
theorem orientationLineBundle_trivial_line_opposite_charts :
    ∃ P ∈ (orientationLineBundle (isRealVectorBundle_of_vectorBundle ℝ
        (Bundle.Trivial B ℝ))).1.1.pretrivializationAtlas,
      ∃ P' ∈ (orientationLineBundle (isRealVectorBundle_of_vectorBundle ℝ
          (Bundle.Trivial B ℝ))).1.1.pretrivializationAtlas,
        P.baseSet = Set.univ ∧ P'.baseSet = Set.univ ∧
          ∀ (x : B) (f : Module.orientationLine (Bundle.Trivial B ℝ x)),
            (P' ⟨x, f⟩).2 = -(P ⟨x, f⟩).2 := by
  have : MemTrivializationAtlas (Bundle.Trivial.trivialization B ℝ) := ⟨Set.mem_singleton _⟩
  have he := isLinearChart_transFiberHomeomorph (Bundle.Trivial.trivialization B ℝ)
  obtain ⟨he', hmem, h⟩ := orientationLineBundle_chart_neg
    (isRealVectorBundle_of_vectorBundle ℝ (Bundle.Trivial B ℝ)) he
  refine ⟨_, orientationChart_mem_atlas _ he, _, hmem, rfl, rfl, fun x f => ?_⟩
  have hpow : (-1 : ℝ) ^ Module.finrank ℝ ℝ = -1 := by rw [Module.finrank_self, pow_one]
  rw [h x (Set.mem_univ x) f, hpow, neg_one_mul]

end Fibre

end OrientationLineBundleSanity
