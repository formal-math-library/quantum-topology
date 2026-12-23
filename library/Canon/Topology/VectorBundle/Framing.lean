import Canon.LinearAlgebra.ProjectiveGeneralLinearGroup
import Canon.Topology.FiberBundle.Principal
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.VectorBundle.Constructions
import Mathlib.Topology.UnitInterval

/-!
# Framings of vector bundles and the bundle of frames

We use the terminology of Davis–Kirk. To trivialize a vector bundle is to identify it with the
product bundle; a framing is such an identification considered up to homotopy. For a bundle of
rank `n`, the bases of its fibres are the points of a principal bundle with group `GL(n, ℝ)`.

The topology on the set of frames comes from a fibre prebundle. In a trivialization of `E` from
the atlas, a frame becomes an invertible matrix. Changing the trivialization multiplies this
matrix on the left by that of the coordinate change, which varies continuously over the base.

## Main definitions

* `Bundle.Framing`: a global trivialization.
* `Bundle.Framing.HomotopyClass`: the homotopy classes of global trivializations.
* `Bundle.StableFraming`: framings after adding trivial bundles, modulo stabilization.
* `Bundle.frameBundle`: the frames, as a principal bundle.
-/

open Bundle Set
open MulOpposite Topology

/-- A global trivialization of the vector bundle `P` over `M` with fibre `V`: a homeomorphism
from the total space to `M × V` which covers the identity of `M` and restricts to a linear map on
every fibre. For `V = ℝⁿ` this amounts to `n` sections that form a basis at each point, namely
those corresponding to the standard basis vectors.

Convention: the scalars may be any semiring and the fibre any topological module over it; a standard treatment has real bundles with fibre `ℝⁿ`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.210.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, Definition 2.1.45; Lurie, On the
classification of topological field theories, arXiv:0905.0465, Variant 1.2.14; Cohen, Bundles,
Manifolds, and Homotopy
See more: teleman-five-lectures-tft p.21 -/
structure Bundle.Framing
    (S : Type*) [Semiring S] {M : Type*} [TopologicalSpace M] (V : Type*) [TopologicalSpace V]
    [AddCommMonoid V] [Module S V] (P : M → Type*) [TopologicalSpace (TotalSpace V P)]
    [∀ m, AddCommMonoid (P m)] [∀ m, Module S (P m)] where
  /-- The underlying trivialization, which identifies `P` with the product. -/
  toTrivialization : Trivialization V (π V P)
  /-- Its domain lies over every point of the base. -/
  baseSet_eq_univ : toTrivialization.baseSet = univ
  /-- Its restriction to each fibre is linear. -/
  isLinear : toTrivialization.IsLinear S

namespace Bundle.Framing

variable {S M V : Type*}
variable [Semiring S] [TopologicalSpace M] [TopologicalSpace V] [AddCommMonoid V] [Module S V]
variable {P : M → Type*} [TopologicalSpace (TotalSpace V P)]
variable [∀ m, AddCommMonoid (P m)] [∀ m, Module S (P m)]

/-- The domain of a global trivialization is the entire total space. -/
theorem source_eq_univ (τ : Framing S V P) : τ.toTrivialization.source = univ :=
  τ.toTrivialization.source_eq.trans (by rw [τ.baseSet_eq_univ, preimage_univ])

/-- A global trivialization is continuous everywhere on the total space. -/
theorem continuous_toTrivialization (τ : Framing S V P) : Continuous τ.toTrivialization := by
  have hτ : ContinuousOn τ.toTrivialization τ.toTrivialization.source :=
    τ.toTrivialization.continuousOn
  rwa [τ.source_eq_univ, continuousOn_univ] at hτ

/-- The global trivialization given by a homeomorphism onto the product, provided that it
respects the projections to the base and is linear on every fibre. -/
def ofHomeomorph (Φ : TotalSpace V P ≃ₜ M × V)
    (hfst : ∀ z, (Φ z).1 = z.proj)
    (hfib : ∀ m, IsLinearMap S fun w : P m => (Φ ⟨m, w⟩).2) :
    Framing S V P where
  toTrivialization :=
    { Φ.toOpenPartialHomeomorph with
      baseSet := univ
      open_baseSet := isOpen_univ
      source_eq := preimage_univ.symm
      target_eq := univ_prod_univ.symm
      proj_toFun := fun z _ => hfst z }
  baseSet_eq_univ := rfl
  isLinear := ⟨fun m _ => hfib m⟩

variable (S V P) in
/-- The homotopy relation on global trivializations. A homotopy from `τ₀` to `τ₁` is a family `G`
of global trivializations indexed by `[0, 1]`, starting at `τ₀` and ending at `τ₁`, such that the
value of `G t` at a point of the total space is continuous in `t` and the point jointly. -/
def Homotopic : Setoid (Framing S V P) where
  r τ₀ τ₁ := ∃ G : unitInterval → Framing S V P,
    G 0 = τ₀ ∧ G 1 = τ₁ ∧
      Continuous fun z : unitInterval × TotalSpace V P => (G z.1).toTrivialization z.2
  iseqv :=
    { refl := fun τ =>
        ⟨fun _ => τ, rfl, rfl, τ.continuous_toTrivialization.comp continuous_snd⟩
      symm := by
        rintro _ _ ⟨G, rfl, rfl, hG⟩
        have hflip : Continuous fun z : unitInterval × TotalSpace V P =>
            (unitInterval.symm z.1, z.2) :=
          (unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd
        exact ⟨fun s => G (unitInterval.symm s), congrArg G unitInterval.symm_zero,
          congrArg G unitInterval.symm_one, hG.comp hflip⟩
      trans := by
        rintro _ τ _ ⟨G, rfl, hG₁, hG⟩ ⟨K, hK₀, rfl, hK⟩
        -- A retraction of the real line onto the interval lets each homotopy run at double speed.
        obtain ⟨clamp, hclamp, hlow, hhigh⟩ : ∃ c : ℝ → unitInterval, Continuous c ∧
            (∀ s : ℝ, s ≤ 0 → c s = 0) ∧ (∀ s : ℝ, 1 ≤ s → c s = 1) :=
          ⟨projIcc 0 1 zero_le_one, continuous_projIcc,
            fun _ hs => projIcc_of_le_left _ hs, fun _ hs => projIcc_of_right_le _ hs⟩
        have hleft : Continuous fun z : unitInterval × TotalSpace V P =>
            (clamp (2 * (z.1 : ℝ)), z.2) := by fun_prop
        have hright : Continuous fun z : unitInterval × TotalSpace V P =>
            (clamp (2 * (z.1 : ℝ) - 1), z.2) := by fun_prop
        have htwice : Continuous fun z : unitInterval × TotalSpace V P =>
            2 * (z.1 : ℝ) := by fun_prop
        have hone : Continuous fun _ : unitInterval × TotalSpace V P => (1 : ℝ) :=
          continuous_const
        have hmatch : ∀ z : unitInterval × TotalSpace V P, 2 * (z.1 : ℝ) = 1 →
            (G (clamp (2 * (z.1 : ℝ)))).toTrivialization z.2 =
              (K (clamp (2 * (z.1 : ℝ) - 1))).toTrivialization z.2 := by
          intro z hz
          rw [hhigh _ hz.ge, hlow _ (sub_nonpos.2 hz.le), hG₁, hK₀]
        have hglue := (hG.comp hleft).if_le (hK.comp hright) htwice hone hmatch
        refine ⟨fun s => if 2 * (s : ℝ) ≤ 1 then G (clamp (2 * (s : ℝ)))
          else K (clamp (2 * (s : ℝ) - 1)), ?_, ?_, hglue.congr fun z => ?_⟩
        · have h₀ : 2 * ((0 : unitInterval) : ℝ) ≤ 0 := by simp
          exact (if_pos (h₀.trans zero_le_one)).trans (congrArg G (hlow _ h₀))
        · have hn : ¬ 2 * ((1 : unitInterval) : ℝ) ≤ 1 := by norm_num
          have h₁ : 1 ≤ 2 * ((1 : unitInterval) : ℝ) - 1 := by norm_num
          exact (if_neg hn).trans (congrArg K (hhigh _ h₁))
        · simp only [Function.comp_apply]
          split_ifs <;> rfl }

variable (S V P) in
/-- The framings of the vector bundle `P`: its global trivializations modulo the homotopy
relation `Bundle.Framing.Homotopic`. In the convention below, `B`, `F` and `E` stand for the base
`M`, the fibre `V` and the bundle `P`.

Convention: a homotopy is continuous jointly in its parameter `t`, a point of the closed unit interval, and the point of `E`, as a map to `B × F`; the scalars may be any semiring and the fibre any topological module over it, where a standard treatment has real bundles with fibre `ℝⁿ`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.210.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, Definition 2.1.45; Lurie, On the
classification of topological field theories, arXiv:0905.0465, Variant 1.2.14; Cohen, Bundles,
Manifolds, and Homotopy -/
def HomotopyClass : Type _ :=
  Quotient (Homotopic S V P)

end Bundle.Framing

section Stable

variable {M : Type*} [TopologicalSpace M]
variable {V : Type*} [TopologicalSpace V] [AddCommMonoid V] [Module ℝ V]
variable {P : M → Type*} [TopologicalSpace (TotalSpace V P)]
variable [∀ m, AddCommMonoid (P m)] [∀ m, Module ℝ (P m)]

/-- The relation saying that `τ'` stabilizes `τ`. Writing `P ⊕ ℝʳ⁺¹` as `(P ⊕ ℝʳ) ⊕ ℝ`, the
trivialization `τ'` is the sum of `τ` with the identity: the last coordinate is unchanged, and the
remaining ones are transformed by `τ`. -/
def Bundle.Framing.IsStabilization {r : ℕ}
    (τ : Framing ℝ (V × (Fin r → ℝ)) (P ×ᵇ Trivial M (Fin r → ℝ)))
    (τ' : Framing ℝ (V × (Fin (r + 1) → ℝ)) (P ×ᵇ Trivial M (Fin (r + 1) → ℝ))) : Prop :=
  ∀ (m : M) (p : P m) (y : Fin r → ℝ) (s : ℝ),
    (τ'.toTrivialization ⟨m, (p, Fin.snoc (α := fun _ => ℝ) y s)⟩).2 =
      ((τ.toTrivialization ⟨m, (p, y)⟩).2.1,
        Fin.snoc (α := fun _ => ℝ) (τ.toTrivialization ⟨m, (p, y)⟩).2.2 s)

variable (V P) in
/-- The stable framings of `P`. Each is represented by a framing of `P ⊕ ℝʳ` for some `r`, and
the class of a trivialization is identified with the class of any stabilization of it. -/
def Bundle.StableFraming :
    Type _ :=
  Quot fun c₀ c₁ : (Σ r : ℕ, Framing.HomotopyClass ℝ (V × (Fin r → ℝ))
      (P ×ᵇ Trivial M (Fin r → ℝ))) =>
    ∃ (r : ℕ) (τ : Framing ℝ (V × (Fin r → ℝ)) (P ×ᵇ Trivial M (Fin r → ℝ)))
      (τ' : Framing ℝ (V × (Fin (r + 1) → ℝ)) (P ×ᵇ Trivial M (Fin (r + 1) → ℝ))),
      τ.IsStabilization τ' ∧ c₀ = ⟨r, Quotient.mk _ τ⟩ ∧ c₁ = ⟨r + 1, Quotient.mk _ τ'⟩

end Stable

namespace Bundle.FrameBundle

/-- The group isomorphism from the linear automorphisms of `ℝᵈ` to `GL(d, ℝ)` that takes the
matrix with respect to the standard basis. -/
noncomputable def toGL (d : ℕ) :
    ((Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) ≃* GL (Fin d) ℝ :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ (Fin d → ℝ)).symm.trans (Units.mapEquiv
    LinearMap.toMatrixAlgEquiv'.toMulEquiv)

/-- The matrix underlying `toGL d T` is the standard matrix of the linear map `T`. -/
theorem coe_toGL {d : ℕ} (T : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) :
    ((toGL d T : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)
      = LinearMap.toMatrix' (T : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) :=
  rfl

/-- To check that a map into `GL(d, ℝ)` is continuous on a set, it suffices to look at its
matrix entries, since the inverse of an invertible matrix depends continuously on it. -/
theorem continuousOn_GL {Y : Type*} [TopologicalSpace Y] {d : ℕ}
    {g : Y → GL (Fin d) ℝ} {U : Set Y}
    (hg : ContinuousOn (fun y => (g y : Matrix (Fin d) (Fin d) ℝ)) U) :
    ContinuousOn g U := by
  have hginv : ContinuousOn
      (fun y => (((g y)⁻¹ : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)) U := by
    intro y hy
    have hunit := (Matrix.isUnit_iff_isUnit_det (g y : Matrix (Fin d) (Fin d) ℝ)).1 (g y).isUnit
    simp only [Matrix.coe_units_inv]
    refine (continuousAt_matrix_inv _ ?_).comp_continuousWithinAt (hg y hy)
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hunit.ne_zero
  have hboth := hg.prodMk (continuous_op.comp_continuousOn hginv)
  exact Units.isEmbedding_embedProduct.continuousOn_iff.2 hboth

/-- Coordinates on an `n`-dimensional model fibre, obtained by choosing a basis. -/
noncomputable def modelEquiv {n : ℕ} (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hd : Module.finrank ℝ V = n) : V ≃ₗ[ℝ] (Fin n → ℝ) :=
  (Module.finBasisOfFinrankEq ℝ V hd).equivFun

variable {B : Type*} [TopologicalSpace B] {n : ℕ}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (σ : F ≃ₗ[ℝ] (Fin n → ℝ))
variable (E : B → Type*) [TopologicalSpace (TotalSpace F E)]
variable [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
variable [FiberBundle F E] [VectorBundle ℝ F E]

variable (n) in
/-- A frame at `x` is a linear isomorphism from `ℝⁿ` to the fibre `E x`; the corresponding basis
of the fibre consists of the images of the standard basis vectors. -/
abbrev Frame (x : B) : Type _ :=
  (Fin n → ℝ) ≃ₗ[ℝ] E x

variable {E} in
/-- The invertible matrix that expresses a frame at `x` in the coordinates of a trivialization
`t` defined over `x`. -/
noncomputable def chart (t : Trivialization F (π F E)) [t.IsLinear ℝ]
    {x : B} (hx : x ∈ t.baseSet) (g : Frame n E x) :
    GL (Fin n) ℝ :=
  toGL n (g.trans ((t.linearEquivAt ℝ x hx).trans σ))

/-- A frame at `x` read off from the preferred trivialization there. The inverse of a chart takes
this value at points outside its domain. -/
noncomputable def Frame.default (x : B) : Frame n E x :=
  σ.symm.trans
    ((trivializationAt F E x).linearEquivAt ℝ x (mem_baseSet_trivializationAt F E x)).symm

/-- The topology on the frames at `x`, induced from `GL(n, ℝ)` by the matrix in the preferred
trivialization at `x`. -/
@[instance_reducible]
noncomputable def fibreTopology (x : B) : TopologicalSpace (Frame n E x) :=
  TopologicalSpace.induced (chart σ _ (mem_baseSet_trivializationAt F E x)) inferInstance

open scoped Classical in
variable {E} in
/-- A trivialization `t` of `E` gives a chart on frames: over the base set of `t`, it sends a
frame to the pair of its base point and its matrix with respect to `t`. -/
noncomputable def pretrivialization (t : Trivialization F (π F E)) [t.IsLinear ℝ] :
    Pretrivialization (GL (Fin n) ℝ)
      (π (GL (Fin n) ℝ) (Frame n E)) where
  toFun z := (z.proj, if hz : z.proj ∈ t.baseSet then chart σ t hz z.snd else 1)
  invFun y := TotalSpace.mk y.1 (if hy : y.1 ∈ t.baseSet then
    ((toGL n).symm y.2).trans (σ.symm.trans (t.linearEquivAt ℝ y.1 hy).symm)
    else Frame.default σ E y.1)
  source := π (GL (Fin n) ℝ) (Frame n E) ⁻¹' t.baseSet
  target := t.baseSet ×ˢ univ
  map_source' := fun _ hz => ⟨hz, mem_univ _⟩
  map_target' := fun _ hy => hy.1
  left_inv' := by
    rintro ⟨x, g⟩ (hx : x ∈ t.baseSet)
    dsimp only
    simp only [dif_pos hx, chart, MulEquiv.symm_apply_apply]
    refine congrArg (TotalSpace.mk x) (LinearEquiv.ext fun w => ?_)
    simp only [LinearEquiv.symm_apply_apply, LinearEquiv.trans_apply]
  right_inv' := by
    rintro ⟨x, C⟩ ⟨(hx : x ∈ t.baseSet), -⟩
    dsimp only
    simp only [dif_pos hx, chart]
    refine Prod.ext rfl (Eq.trans (congrArg (toGL n) (LinearEquiv.ext fun w => ?_))
      ((toGL n).apply_symm_apply C))
    simp only [LinearEquiv.apply_symm_apply, LinearEquiv.trans_apply]
  open_target := t.open_baseSet.prod isOpen_univ
  baseSet := t.baseSet
  open_baseSet := t.open_baseSet
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

open scoped Classical in
/-- The value of the chart of `t` at a frame whose base point lies in the base set of `t`. -/
theorem pretriv_apply (t : Trivialization F (π F E)) [t.IsLinear ℝ]
    {x : B} (hx : x ∈ t.baseSet) (g : Frame n E x) :
    pretrivialization σ t ⟨x, g⟩ = (x, chart σ t hx g) :=
  Prod.ext rfl (dif_pos hx)

variable (n) in
/-- The right action of `GL(n, ℝ)` on frames: a matrix acts by precomposing a frame with the
automorphism of `ℝⁿ` that it represents. -/
noncomputable instance instMulActionFrame : MulAction (GL (Fin n) ℝ)ᵐᵒᵖ
    (TotalSpace (GL (Fin n) ℝ) (Frame n E)) where
  smul c z := TotalSpace.mk z.proj (((toGL n).symm c.unop).trans z.snd)
  one_smul z := congrArg (TotalSpace.mk z.proj) (LinearEquiv.ext fun y => by simp)
  mul_smul c₁ c₂ z := congrArg (TotalSpace.mk z.proj) (by rw [unop_mul, map_mul]; rfl)

omit [∀ x, TopologicalSpace (E x)] [TopologicalSpace B] in
variable {E} in
/-- The right action written out on a frame: precomposition with the automorphism of `ℝⁿ` that
the matrix represents. -/
theorem smul_def
    (c : (GL (Fin n) ℝ)ᵐᵒᵖ) (z : TotalSpace (GL (Fin n) ℝ) (Frame n E)) :
    c • z = ⟨z.proj, ((toGL n).symm c.unop).trans z.snd⟩ :=
  rfl

/-- Read in a chart, the action of `C` multiplies the matrix of a frame by `C` from the right. -/
theorem pretriv_smul
    (t : Trivialization F (π F E)) [t.IsLinear ℝ]
    (z : TotalSpace (GL (Fin n) ℝ) (Frame n E))
    (hz : z.proj ∈ t.baseSet) (C : GL (Fin n) ℝ) :
    pretrivialization σ t (op C • z) =
      (z.proj, (pretrivialization σ t z).2 * C) := by
  obtain ⟨x, f⟩ := z
  replace hz : x ∈ t.baseSet := hz
  have hmat : toGL n (f.trans ((t.linearEquivAt ℝ x hz).trans σ) * (toGL n).symm C) =
      chart σ t hz f * C := by
    rw [map_mul (toGL n), MulEquiv.apply_symm_apply, chart]
  rw [pretriv_apply σ E t hz f]
  exact (pretriv_apply σ E t hz (((toGL n).symm C).trans f)).trans (congrArg (Prod.mk x) hmat)

variable [FiniteDimensional ℝ F]

/-- For two trivializations in the atlas of `E`, the matrix of the change of coordinates is a
continuous function of the base point on the overlap. -/
theorem continuousOn_transition
    (t t' : Trivialization F (π F E)) [MemTrivializationAtlas t] [MemTrivializationAtlas t'] :
    ContinuousOn
      (fun x => toGL n
        ((σ.symm.trans (t'.coordChangeL ℝ t x).toLinearEquiv).trans σ))
      (t'.baseSet ∩ t.baseSet) := by
  -- Continuity is checked on the entry in row `i` and column `j`.
  refine continuousOn_GL (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_)
  have hσcont := LinearMap.continuous_of_finiteDimensional σ.toLinearMap
  have hvec := (continuousOn_coordChange ℝ t' t).clm_apply
    (continuousOn_const (c := σ.symm (Pi.single j 1)))
  simp only [LinearMap.toMatrix'_apply, coe_toGL]
  exact ((continuous_apply i).comp hσcont).comp_continuousOn hvec

/-- The fibre prebundle of frames, with one chart for each trivialization in the atlas
of `E`. -/
noncomputable def chartPrebundle : @FiberPrebundle B (GL (Fin n) ℝ)
    (Frame n E) _ _ (fibreTopology σ E) :=
  letI := fibreTopology σ E
  { pretrivializationAtlas :=
      range fun s : {t : Trivialization F (π F E) // MemTrivializationAtlas t} =>
        haveI := s.2
        pretrivialization σ s.1
    pretrivializationAt x := pretrivialization σ (trivializationAt F E x)
    mem_base_pretrivializationAt x := mem_baseSet_trivializationAt F E x
    pretrivialization_mem_atlas := fun b => ⟨⟨trivializationAt F E b, inferInstance⟩, rfl⟩
    totalSpaceMk_isInducing x := by
      have hfac : pretrivialization σ (trivializationAt F E x) ∘ TotalSpace.mk x =
          Prod.mk x ∘ chart σ (trivializationAt F E x) (mem_baseSet_trivializationAt F E x) :=
        funext fun g => pretriv_apply σ E _ _ g
      rw [hfac]
      exact (isEmbedding_prodMkRight x).isInducing.comp (IsInducing.induced _)
    continuous_trivChange := by
      rintro _ ⟨⟨t, ht⟩, rfl⟩ _ ⟨⟨t', ht'⟩, rfl⟩
      -- In coordinates, one multiplies on the left by the transition matrix.
      refine (continuousOn_fst.prodMk
        (((continuousOn_transition σ E t t').comp continuousOn_fst fun _ hy =>
          ⟨hy.1.1, hy.2⟩).mul continuousOn_snd)).congr ?_
      rintro ⟨b, C⟩ ⟨⟨(hb' : b ∈ t'.baseSet), -⟩, (hb : b ∈ t.baseSet)⟩
      simp only [Function.comp_apply]
      change pretrivialization σ t ⟨b, _⟩ = _
      rw [pretriv_apply σ E t hb, dif_pos hb', chart, Pi.mul_apply, Function.comp_apply]
      refine Prod.ext rfl ?_
      conv_rhs => rw [← (toGL n).apply_symm_apply C, ← map_mul]
      refine congrArg (toGL n) (LinearEquiv.ext fun y => ?_)
      simp [Trivialization.coe_coordChangeL' t' t ⟨hb', hb⟩] }

/-- The topology on the space of all frames that the prebundle of charts defines; each chart
over the atlas of `E` is a homeomorphism for it. -/
@[instance_reducible]
noncomputable def totalSpaceTopology :
    TopologicalSpace (TotalSpace (GL (Fin n) ℝ) (Frame n E)) :=
  letI := fibreTopology σ E
  FiberPrebundle.totalSpaceTopology (chartPrebundle σ E)

/-- The local trivialization of the frames that a trivialization in the atlas of `E`
provides. -/
noncomputable def triv
    (t : Trivialization F (π F E)) [MemTrivializationAtlas t] :
    @Trivialization B (GL (Fin n) ℝ) _ _ _
      (totalSpaceTopology σ E) (π (GL (Fin n) ℝ) (Frame n E)) :=
  letI := fibreTopology σ E
  (chartPrebundle σ E).trivializationOfMemPretrivializationAtlas
    ⟨⟨t, inferInstance⟩, rfl⟩

/-- Matrices act continuously on the space of frames: in a chart the action is matrix
multiplication. -/
theorem continuousSMul : @ContinuousSMul (GL (Fin n) ℝ)ᵐᵒᵖ
    (TotalSpace (GL (Fin n) ℝ) (Frame n E)) _ _ (totalSpaceTopology σ E) := by
  let := fibreTopology σ E
  let := totalSpaceTopology σ E
  refine ⟨continuous_iff_continuousAt.2 ?_⟩
  rintro ⟨c, z⟩
  let Θ := triv σ E (trivializationAt F E z.proj)
  have hz : Θ.source ∈ 𝓝 z :=
    Θ.open_source.mem_nhds (mem_baseSet_trivializationAt F E z.proj)
  have hev : ∀ᶠ y in 𝓝 (c, z), y.2 ∈ Θ.source :=
    continuous_snd.continuousAt.preimage_mem_nhds hz
  have hΘ : ContinuousAt
      (fun y : (GL (Fin n) ℝ)ᵐᵒᵖ × TotalSpace (GL (Fin n) ℝ) (Frame n E) => Θ y.2) (c, z) :=
    (Θ.continuousOn.continuousAt hz).comp continuous_snd.continuousAt (x := (c, z))
  -- Matrix multiplication in the chart `Θ`, to be compared with the action near `(c, z)`.
  have hprod := hΘ.fst.prodMk
    (hΘ.snd.mul (continuous_unop.comp continuous_fst).continuousAt)
  refine (Θ.toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left (f := fun
    y : (GL (Fin n) ℝ)ᵐᵒᵖ × TotalSpace (GL (Fin n) ℝ) (Frame n E) => y.1 • y.2) hev).2 ?_
  refine hprod.congr ?_
  filter_upwards [hev] with y hy
  have hact := pretriv_smul σ E (trivializationAt F E z.proj) y.2 hy y.1.unop
  refine Eq.trans ?_ hact.symm
  exact Prod.ext (Θ.coe_fst hy) rfl

end Bundle.FrameBundle

variable {M : Type*} [TopologicalSpace M] {n : ℕ}
variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable (P : M → Type*) [TopologicalSpace (TotalSpace V P)]
variable [∀ m, AddCommGroup (P m)] [∀ m, Module ℝ (P m)] [∀ m, TopologicalSpace (P m)]
variable [FiberBundle V P] [VectorBundle ℝ V P]

/-- The principal `GL(n, ℝ)`-bundle of frames of a real vector bundle `P` over `M` of rank `n`.
Its fibre over `m` consists of the ordered bases of `P m`; such a basis is recorded as the linear
isomorphism from `ℝⁿ` to `P m` that sends the standard basis to it, and a matrix `g` acts on the
right by composition, `f · g = f ∘ g`. The frame bundle of a manifold is the case where `P` is its
tangent bundle. In the convention below, `B`, `F` and `E` stand for the base `M`, the fibre `V`
and the bundle `P`.

Convention: the model fibre is any normed space `F` with `finrank ℝ F = n`; a chosen basis of `F` identifies it with `ℝⁿ`, and the total space has the topology in which each trivialization of `E` gives a chart sending a frame to its matrix, the one induced from `B × Eⁿ` by the vectors of the frames.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.100.
See more: Miller, Lectures on Algebraic Topology (18.905/906), Lecture 55, after Construction 55.4
(principalization); Michor, Topics in Differential Geometry; Freed, Bordism: old and new, (9.4)
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.101.
See more: Miller, Lectures on Algebraic Topology (18.905/906), Lecture 55, after Construction 55.4
(principalization); Michor, Topics in Differential Geometry; Freed, Bordism: old and new, (9.4) -/
noncomputable def Bundle.frameBundle
    (hn : Module.finrank ℝ V = n) : PrincipalBundle (GL (Fin n) ℝ) M where
  E := TotalSpace (GL (Fin n) ℝ) (FrameBundle.Frame n P)
  topologicalSpace := FrameBundle.totalSpaceTopology (FrameBundle.modelEquiv V hn) P
  continuousSMul := FrameBundle.continuousSMul (FrameBundle.modelEquiv V hn) P
  proj := TotalSpace.proj
  proj_smul _ _ := rfl
  exists_trivialization m :=
    ⟨FrameBundle.triv (FrameBundle.modelEquiv V hn) P (trivializationAt V P m),
      mem_baseSet_trivializationAt V P m, fun z hz C =>
        congrArg Prod.snd (FrameBundle.pretriv_smul (FrameBundle.modelEquiv V hn) P _ z hz C)⟩
