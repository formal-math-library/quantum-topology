import Canon.Topology.VectorBundle.Framing
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Tests for trivializations of vector bundles and for the frame bundle

The product trivialization of the trivial bundle, the frame of sections and the isomorphism with
the product bundle that a trivialization `Bundle.Framing` carries, and bundles without one.
Then framings, the homotopy classes of trivializations (`Bundle.Framing.HomotopyClass`): the
trivial line bundle over a point has two.

Last the frame bundle `Bundle.frameBundle`: its points are the ordered bases of the fibres, the
group `GL(n, ℝ)` acts on the right by `(f · g)ᵢ = ∑ⱼ gⱼᵢ fⱼ`, simply transitively on each
fibre, and the fibre of the bundle is the quotient of frames times `ℝⁿ` by this action. The
topology of the frame bundle is the one induced from `B × Eⁿ` by the `n` vectors of a frame, so
that it does not depend on the basis of the model fibre used to build it. The frame bundle of a
trivial bundle, and that of a normed space, is `B × GL(n, ℝ)`; a field of frames of the trivial
bundle is a continuous section exactly when its matrix is continuous.
-/

namespace Bundle.Framing.Sanity

open Bundle Set MulOpposite

/-! ### The example: the trivial bundle -/

/-- The product trivialization of the trivial bundle `B × F → B`. -/
noncomputable def trivial (B F : Type*) [TopologicalSpace B] [NormedAddCommGroup F]
    [NormedSpace ℝ F] : Bundle.Framing ℝ F (Bundle.Trivial B F) where
  toTrivialization := Bundle.Trivial.trivialization B F
  baseSet_eq_univ := rfl
  isLinear := inferInstance

/-- The product trivialization is the identity of `B × F`. -/
theorem trivial_apply (B F : Type*) [TopologicalSpace B] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (b : B) (v : F) :
    (trivial B F).toTrivialization ⟨b, v⟩ = (b, v) :=
  rfl

/-! ### A trivialization is a fibrewise linear isomorphism with the product bundle -/

/-- A trivialization covers the identity of the base. -/
theorem toTrivialization_fst {R B F : Type*} [Semiring R] [TopologicalSpace B]
    [TopologicalSpace F] [AddCommMonoid F] [Module R F] {E : B → Type*}
    [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommMonoid (E x)] [∀ x, Module R (E x)]
    (φ : Bundle.Framing R F E) (p : TotalSpace F E) : (φ.toTrivialization p).1 = p.proj :=
  φ.toTrivialization.coe_fst (by
    rw [φ.toTrivialization.source_eq, φ.baseSet_eq_univ]
    exact mem_univ p)

/-- A trivialization is additive on every fibre. -/
theorem toTrivialization_add {R B F : Type*} [Semiring R] [TopologicalSpace B]
    [TopologicalSpace F] [AddCommMonoid F] [Module R F] {E : B → Type*}
    [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommMonoid (E x)] [∀ x, Module R (E x)]
    (φ : Bundle.Framing R F E) (b : B) (v w : E b) :
    (φ.toTrivialization ⟨b, v + w⟩).2 =
      (φ.toTrivialization ⟨b, v⟩).2 + (φ.toTrivialization ⟨b, w⟩).2 :=
  (φ.isLinear.linear b (φ.baseSet_eq_univ ▸ mem_univ b)).map_add v w

/-- A trivialization commutes with the scalars on every fibre. -/
theorem toTrivialization_smul {R B F : Type*} [Semiring R] [TopologicalSpace B]
    [TopologicalSpace F] [AddCommMonoid F] [Module R F] {E : B → Type*}
    [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommMonoid (E x)] [∀ x, Module R (E x)]
    (φ : Bundle.Framing R F E) (b : B) (c : R) (v : E b) :
    (φ.toTrivialization ⟨b, c • v⟩).2 = c • (φ.toTrivialization ⟨b, v⟩).2 :=
  (φ.isLinear.linear b (φ.baseSet_eq_univ ▸ mem_univ b)).map_smul c v

/-- The isomorphism of the total space with the product `B × F` that a trivialization is. -/
def toHomeomorph {R B F : Type*} [Semiring R] [TopologicalSpace B] [TopologicalSpace F]
    [AddCommMonoid F] [Module R F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
    [∀ x, AddCommMonoid (E x)] [∀ x, Module R (E x)] (φ : Bundle.Framing R F E) :
    TotalSpace F E ≃ₜ B × F :=
  φ.toTrivialization.toOpenPartialHomeomorph.toHomeomorphOfSourceEqUnivTargetEqUniv
    (by rw [φ.toTrivialization.source_eq, φ.baseSet_eq_univ, preimage_univ])
    (by rw [φ.toTrivialization.target_eq, φ.baseSet_eq_univ, univ_prod_univ])

/-- The isomorphism with the product bundle is the trivialization. -/
theorem toHomeomorph_apply {R B F : Type*} [Semiring R] [TopologicalSpace B]
    [TopologicalSpace F] [AddCommMonoid F] [Module R F] {E : B → Type*}
    [TopologicalSpace (TotalSpace F E)]
    [∀ x, AddCommMonoid (E x)] [∀ x, Module R (E x)] (φ : Bundle.Framing R F E)
    (p : TotalSpace F E) : toHomeomorph φ p = φ.toTrivialization p :=
  rfl

/-- Conversely an isomorphism with the product bundle, over the identity of `B` and linear on
the fibres, is a trivialization: the two descriptions give each other back. -/
theorem toHomeomorph_ofHomeomorph {R B F : Type*} [Semiring R] [TopologicalSpace B]
    [TopologicalSpace F] [AddCommMonoid F] [Module R F] {E : B → Type*}
    [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommMonoid (E x)] [∀ x, Module R (E x)]
    (h : TotalSpace F E ≃ₜ B × F) (hproj : ∀ p, (h p).1 = p.proj)
    (hlin : ∀ b, IsLinearMap R fun v : E b => (h ⟨b, v⟩).2) :
    toHomeomorph (Bundle.Framing.ofHomeomorph h hproj hlin) = h :=
  Homeomorph.ext fun _ => rfl

/-! ### The frame of sections -/

/-- The fibre coordinate of a trivialization at `b`: a linear isomorphism `E_b ≃ F`. -/
noncomputable def fiberEquiv {R B F : Type*} [Semiring R] [TopologicalSpace B]
    [TopologicalSpace F] [AddCommMonoid F] [Module R F] {E : B → Type*}
    [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommMonoid (E x)] [∀ x, Module R (E x)]
    (φ : Bundle.Framing R F E) (b : B) : E b ≃ₗ[R] F :=
  haveI := φ.isLinear
  φ.toTrivialization.linearEquivAt R b (φ.baseSet_eq_univ ▸ mem_univ b)

/-- The frame of a trivialization with fibre `ℝⁿ`: the basis `σ_1(b), …, σ_n(b)` of the fibre
`E_b`, the vectors that the trivialization sends to the standard basis of `ℝⁿ`. -/
noncomputable def frame {n : ℕ} {B : Type*} [TopologicalSpace B] {E : B → Type*}
    [TopologicalSpace (TotalSpace (Fin n → ℝ) E)] [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] (φ : Bundle.Framing ℝ (Fin n → ℝ) E) (b : B) :
    Module.Basis (Fin n) ℝ (E b) :=
  (Pi.basisFun ℝ (Fin n)).map (fiberEquiv φ b).symm

/-- The trivialization sends the `i`-th vector of the frame at `b` to `(b, e_i)`. -/
theorem toTrivialization_frame {n : ℕ} {B : Type*} [TopologicalSpace B] {E : B → Type*}
    [TopologicalSpace (TotalSpace (Fin n → ℝ) E)] [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] (φ : Bundle.Framing ℝ (Fin n → ℝ) E) (b : B) (i : Fin n) :
    φ.toTrivialization ⟨b, frame φ b i⟩ = (b, Pi.single i 1) := by
  have hf : frame φ b i = (fiberEquiv φ b).symm (Pi.single i 1) := by
    rw [frame, Module.Basis.map_apply, Pi.basisFun_apply]
  have h2 : (φ.toTrivialization ⟨b, frame φ b i⟩).2 = Pi.single i 1 := by
    rw [hf]
    exact (fiberEquiv φ b).apply_symm_apply _
  exact Prod.ext (toTrivialization_fst φ _) h2

/-- Each vector field of the frame is a continuous section of the bundle. -/
theorem continuous_frame {n : ℕ} {B : Type*} [TopologicalSpace B] {E : B → Type*}
    [TopologicalSpace (TotalSpace (Fin n → ℝ) E)] [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] (φ : Bundle.Framing ℝ (Fin n → ℝ) E) (i : Fin n) :
    Continuous fun b => (⟨b, frame φ b i⟩ : TotalSpace (Fin n → ℝ) E) := by
  have key : (fun b => (⟨b, frame φ b i⟩ : TotalSpace (Fin n → ℝ) E)) =
      fun b => (toHomeomorph φ).symm (b, Pi.single i 1) := by
    funext b
    rw [Homeomorph.eq_symm_apply, toHomeomorph_apply, toTrivialization_frame]
  rw [key]
  exact (toHomeomorph φ).symm.continuous.comp (Continuous.prodMk_left _)

/-- A bundle with a trivialization with fibre `ℝⁿ` has fibres of dimension `n`. -/
theorem finrank_fiber {n : ℕ} {B : Type*} [TopologicalSpace B] {E : B → Type*}
    [TopologicalSpace (TotalSpace (Fin n → ℝ) E)] [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] (φ : Bundle.Framing ℝ (Fin n → ℝ) E) (b : B) :
    Module.finrank ℝ (E b) = n := by
  rw [Module.finrank_eq_card_basis (frame φ b), Fintype.card_fin]

/-- The frame of the product trivialization of `B × ℝⁿ` is the constant standard basis. -/
theorem frame_trivial {n : ℕ} (B : Type*) [TopologicalSpace B] (b : B) (i : Fin n) :
    frame (trivial B (Fin n → ℝ)) b i = (Pi.single i 1 : Fin n → ℝ) := by
  have h := toTrivialization_frame (trivial B (Fin n → ℝ)) b i
  rw [trivial_apply] at h
  exact congrArg Prod.snd h

/-- A trivialization over the whole base is determined by its map on the total space. -/
theorem eq_of_toTrivialization_eq {R B F : Type*} [Semiring R] [TopologicalSpace B]
    [TopologicalSpace F] [AddCommMonoid F] [Module R F] {E : B → Type*}
    [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommMonoid (E x)] [∀ x, Module R (E x)]
    (φ ψ : Bundle.Framing R F E) (h : ∀ p, φ.toTrivialization p = ψ.toTrivialization p) :
    φ = ψ := by
  have hh : toHomeomorph φ = toHomeomorph ψ := Homeomorph.ext h
  obtain ⟨t, ht, _⟩ := φ
  obtain ⟨u, hu, _⟩ := ψ
  congr 1
  refine Trivialization.ext' _ _ (OpenPartialHomeomorph.ext _ _ h (fun q => ?_) ?_) (ht.trans hu.symm)
  · exact DFunLike.congr_fun (congrArg Homeomorph.symm hh) q
  · rw [t.source_eq, u.source_eq, ht, hu]

/-! ### A frame of sections gives a trivialization -/

/-- A family of bases of the fibres of a real vector bundle whose `n` vector fields are
continuous sections is the frame of exactly one trivialization: trivializations and frames of
sections are the same data. -/
theorem existsUnique_framing_frame_eq {n : ℕ} {B : Type*} [TopologicalSpace B] {E : B → Type*}
    [TopologicalSpace (TotalSpace (Fin n → ℝ) E)] [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle (Fin n → ℝ) E]
    [VectorBundle ℝ (Fin n → ℝ) E] (β : ∀ b, Module.Basis (Fin n) ℝ (E b))
    (hβ : ∀ i, Continuous fun b => (⟨b, β b i⟩ : TotalSpace (Fin n → ℝ) E)) :
    ∃! φ : Bundle.Framing ℝ (Fin n → ℝ) E, ∀ b i, frame φ b i = β b i := by
  let g : (e : Trivialization (Fin n → ℝ) (π (Fin n → ℝ) E)) → B → Matrix (Fin n) (Fin n) ℝ :=
    fun e b => Matrix.of fun j i => (e ⟨b, β b i⟩).2 j
  have hg : ∀ (e : Trivialization (Fin n → ℝ) (π (Fin n → ℝ) E)) (b₀ : B), b₀ ∈ e.baseSet →
      ContinuousAt (g e) b₀ := fun e b₀ hb₀ =>
    continuousAt_pi.2 fun j => continuousAt_pi.2 fun i => (continuous_apply j).continuousAt.comp
      ((e.continuousOn.continuousAt (e.open_source.mem_nhds (e.mem_source.2 hb₀))).comp
        (f := fun b => (⟨b, β b i⟩ : TotalSpace (Fin n → ℝ) E)) (hβ i).continuousAt).snd
  have hcoord : ∀ (e : Trivialization (Fin n → ℝ) (π (Fin n → ℝ) E)) [MemTrivializationAtlas e]
      (b : B), b ∈ e.baseSet → ∀ c : Fin n → ℝ,
        (e ⟨b, (β b).equivFun.symm c⟩).2 = (g e b).mulVec c := by
    intro e he b hb c
    change e.linearEquivAt ℝ b hb _ = _
    rw [Module.Basis.equivFun_symm_apply, map_sum]
    ext j
    simp [g, Matrix.mulVec, dotProduct, mul_comm]
  have hu : ∀ (e : Trivialization (Fin n → ℝ) (π (Fin n → ℝ) E)) [MemTrivializationAtlas e]
      (b : B), b ∈ e.baseSet → IsUnit (g e b).det := by
    intro e he b hb
    refine (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1
      fun x y hxy => ?_)
    rw [← hcoord e b hb, ← hcoord e b hb] at hxy
    exact (β b).equivFun.symm.injective ((e.linearEquivAt ℝ b hb).injective hxy)
  have hinv : ∀ (e : Trivialization (Fin n → ℝ) (π (Fin n → ℝ) E)) [MemTrivializationAtlas e]
      (b : B), b ∈ e.baseSet → ∀ v : E b,
        (g e b)⁻¹.mulVec (e ⟨b, v⟩).2 = (β b).equivFun v := by
    intro e he b hb v
    have h := hcoord e b hb ((β b).equivFun v)
    rw [LinearEquiv.symm_apply_apply] at h
    rw [h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hu e b hb), Matrix.one_mulVec]
  let h : TotalSpace (Fin n → ℝ) E ≃ₜ B × (Fin n → ℝ) :=
    { toFun := fun p => (p.1, (β p.1).equivFun p.2)
      invFun := fun q => ⟨q.1, (β q.1).equivFun.symm q.2⟩
      left_inv := fun p => congrArg (TotalSpace.mk p.1) ((β p.1).equivFun.symm_apply_apply p.2)
      right_inv := fun q => Prod.ext rfl ((β q.1).equivFun.apply_symm_apply q.2)
      continuous_toFun := by
        refine (FiberBundle.continuous_proj (Fin n → ℝ) E).prodMk
          (continuous_iff_continuousAt.2 fun p₀ => ?_)
        set e := trivializationAt (Fin n → ℝ) E p₀.1
        have hp : p₀ ∈ e.source := e.mem_source.2 (mem_baseSet_trivializationAt _ _ _)
        have hi : ContinuousAt (fun p : TotalSpace (Fin n → ℝ) E => (g e p.1)⁻¹) p₀ :=
          ContinuousAt.comp (g := Inv.inv) (continuousAt_matrix_inv _ (by
            rw [Ring.inverse_eq_inv']
            exact continuousAt_inv₀ (hu e _ (e.mem_source.1 hp)).ne_zero))
            ((hg e _ (e.mem_source.1 hp)).comp
              (FiberBundle.continuous_proj (Fin n → ℝ) E).continuousAt)
        have hm : Continuous fun q : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) => q.1.mulVec q.2 :=
          continuous_fst.matrix_mulVec continuous_snd
        refine (hm.continuousAt.comp (f := fun p : TotalSpace (Fin n → ℝ) E =>
          ((g e p.1)⁻¹, (e p).2))
          (hi.prodMk (e.continuousOn.continuousAt (e.open_source.mem_nhds hp)).snd)).congr ?_
        filter_upwards [e.open_source.mem_nhds hp] with p hp'
        exact hinv e p.1 (e.mem_source.1 hp') p.2
      continuous_invFun := by
        refine continuous_iff_continuousAt.2 fun q₀ => (FiberBundle.continuousAt_totalSpace (Fin n → ℝ) _).2
          ⟨continuous_fst.continuousAt, ?_⟩
        set e := trivializationAt (Fin n → ℝ) E q₀.1
        have hb : q₀.1 ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
        have hm : Continuous fun q : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) => q.1.mulVec q.2 :=
          continuous_fst.matrix_mulVec continuous_snd
        refine (hm.continuousAt.comp (f := fun q : B × (Fin n → ℝ) => (g e q.1, q.2))
          (((hg e _ hb).comp continuous_fst.continuousAt).prodMk continuous_snd.continuousAt)).congr
            ?_
        filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
          (e.open_baseSet.mem_nhds hb)] with q hq
        exact (hcoord e q.1 hq q.2).symm }
  refine ⟨Bundle.Framing.ofHomeomorph h (fun _ => rfl)
    fun b => (β b).equivFun.toLinearMap.isLinear, fun b i => ?_, fun φ hφ => ?_⟩
  · rw [frame, Module.Basis.map_apply, Pi.basisFun_apply, LinearEquiv.symm_apply_eq]
    funext j
    change _ = (β b).equivFun (β b i) j
    rw [Module.Basis.equivFun_self, Pi.single_apply]
    simp [eq_comm]
  · have hlin : ∀ p, φ.toTrivialization p = h p := by
      intro p
      refine Prod.ext (toTrivialization_fst φ p) ?_
      change fiberEquiv φ p.1 p.2 = (β p.1).equivFun p.2
      have he : (fiberEquiv φ p.1).toLinearMap = (β p.1).equivFun.toLinearMap :=
        (β p.1).ext fun i => by
          have hi := congrArg Prod.snd (toTrivialization_frame φ p.1 i)
          rw [hφ] at hi
          funext j
          refine (congrFun hi j).trans ?_
          change _ = (β p.1).equivFun (β p.1 i) j
          rw [Module.Basis.equivFun_self]
          simp [Pi.single_apply, eq_comm]
      exact LinearMap.congr_fun he p.2
    exact eq_of_toTrivialization_eq _ _ hlin

/-! ### Bundles without a trivialization -/

/-- A bundle of lines has no trivialization with fibre `ℝ²`, whatever the topology of its total
space: the fibres have the wrong dimension. -/
theorem isEmpty_framing_of_finrank_ne (B : Type*) [TopologicalSpace B] [Nonempty B]
    [TopologicalSpace (TotalSpace (Fin 2 → ℝ) (Bundle.Trivial B (Fin 1 → ℝ)))] :
    IsEmpty (Bundle.Framing ℝ (Fin 2 → ℝ) (Bundle.Trivial B (Fin 1 → ℝ))) := by
  refine ⟨fun φ => ?_⟩
  obtain ⟨b⟩ := ‹Nonempty B›
  have h := finrank_fiber φ b
  rw [show Module.finrank ℝ (Bundle.Trivial B (Fin 1 → ℝ) b) = 1 from
    (Module.finrank_fin_fun ℝ)] at h
  exact absurd h (by decide)

/-- The product `ℝ × ℝ → ℝ` with the discrete topology on its total space has no
trivialization: the total space of a trivialized bundle over `ℝ` is homeomorphic to `ℝ × ℝ`,
which is not discrete. -/
theorem isEmpty_framing_of_discreteTopology
    [TopologicalSpace (TotalSpace ℝ (fun _ : ℝ => ℝ))]
    [DiscreteTopology (TotalSpace ℝ (fun _ : ℝ => ℝ))] :
    IsEmpty (Bundle.Framing ℝ ℝ (fun _ : ℝ => ℝ)) := by
  refine ⟨fun φ => ?_⟩
  have hd : DiscreteTopology (ℝ × ℝ) := (toHomeomorph φ).discreteTopology
  have h3 := (isPreconnected_univ (α := ℝ × ℝ)).subsingleton
  exact absurd (h3 (mem_univ ((0 : ℝ), (0 : ℝ))) (mem_univ ((1 : ℝ), (0 : ℝ)))) (by simp)

/-! ### Framings: homotopy classes of trivializations -/

/-- The framing that a trivialization represents: its homotopy class. -/
def cls {R B F : Type*} [Semiring R] [TopologicalSpace B] [TopologicalSpace F]
    [AddCommMonoid F] [Module R F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
    [∀ x, AddCommMonoid (E x)] [∀ x, Module R (E x)] (φ : Bundle.Framing R F E) :
    Bundle.Framing.HomotopyClass R F E :=
  Quotient.mk _ φ

/-- Every framing is the class of a trivialization. -/
theorem exists_cls_eq {R B F : Type*} [Semiring R] [TopologicalSpace B] [TopologicalSpace F]
    [AddCommMonoid F] [Module R F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
    [∀ b, AddCommMonoid (E b)] [∀ b, Module R (E b)]
    (x : Bundle.Framing.HomotopyClass R F E) : ∃ φ : Bundle.Framing R F E, cls φ = x :=
  Quotient.exists_rep x

/-- Two trivializations give the same framing exactly when a one-parameter family of
trivializations `H t`, continuous in `t` and in the point of the total space together, joins
the one at `t = 0` to the other at `t = 1`. -/
theorem cls_eq_cls_iff {R B F : Type*} [Semiring R] [TopologicalSpace B] [TopologicalSpace F]
    [AddCommMonoid F] [Module R F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
    [∀ x, AddCommMonoid (E x)] [∀ x, Module R (E x)] (φ ψ : Bundle.Framing R F E) :
    cls φ = cls ψ ↔ ∃ H : unitInterval → Bundle.Framing R F E, H 0 = φ ∧ H 1 = ψ ∧
      Continuous fun q : unitInterval × TotalSpace F E => (H q.1).toTrivialization q.2 :=
  Quotient.eq

/-- Trivializations that agree as maps give the same framing. -/
theorem cls_eq_of_toTrivialization_eq {R B F : Type*} [Semiring R] [TopologicalSpace B]
    [TopologicalSpace F] [AddCommMonoid F] [Module R F] {E : B → Type*}
    [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommMonoid (E x)] [∀ x, Module R (E x)]
    (φ ψ : Bundle.Framing R F E) (h : ∀ p, φ.toTrivialization p = ψ.toTrivialization p) :
    cls φ = cls ψ := by
  rw [eq_of_toTrivialization_eq φ ψ h]

/-- The trivialization `(b, v) ↦ (b, c v)` of the trivial line bundle `B × ℝ`, for `c ≠ 0`. -/
noncomputable def scale (B : Type*) [TopologicalSpace B] (c : ℝ) (hc : c ≠ 0) :
    Bundle.Framing ℝ ℝ (Bundle.Trivial B ℝ) :=
  Bundle.Framing.ofHomeomorph
    ((Bundle.Trivial.homeomorphProd B ℝ).trans
      ((Homeomorph.refl B).prodCongr (Homeomorph.mulLeft₀ c hc)))
    (fun _ => rfl) fun _ => ⟨fun v w => mul_add c v w, fun a v => mul_left_comm c a v⟩

/-- The value of the trivialization `(b, v) ↦ (b, c v)`. -/
theorem scale_apply (B : Type*) [TopologicalSpace B] (c : ℝ) (hc : c ≠ 0) (b : B) (v : ℝ) :
    (scale B c hc).toTrivialization ⟨b, v⟩ = (b, c * v) :=
  rfl

/-- The straight path from `c` to `c'` avoids `0` when `c` and `c'` have the same sign. -/
theorem lineMap_ne_zero {c c' : ℝ} (h : 0 < c * c') (t : unitInterval) :
    (1 - (t : ℝ)) * c + t * c' ≠ 0 := by
  intro h0
  have h1 : 0 ≤ (t : ℝ) := t.2.1
  have h2 : (t : ℝ) ≤ 1 := t.2.2
  have hc : c ≠ 0 := fun hc => by simp [hc] at h
  have h3 : 0 < c ^ 2 := by positivity
  have h4 : (1 - (t : ℝ)) * c ^ 2 + t * (c * c') = 0 := by linear_combination c * h0
  rcases le_total (t : ℝ) (1 / 2) with h5 | h5
  · nlinarith
  · nlinarith

/-- In the trivial line bundle the trivializations `(b, v) ↦ (b, c v)` and `(b, v) ↦ (b, c' v)`
with `c` and `c'` of the same sign give the same framing: the family
`(b, v) ↦ (b, ((1 - t) c + t c') v)` joins them. -/
theorem cls_scale_eq_of_mul_pos (B : Type*) [TopologicalSpace B] (c c' : ℝ) (hc : c ≠ 0)
    (hc' : c' ≠ 0) (h : 0 < c * c') : cls (scale B c hc) = cls (scale B c' hc') := by
  refine (cls_eq_cls_iff _ _).2
    ⟨fun t => scale B ((1 - (t : ℝ)) * c + t * c') (lineMap_ne_zero h t), ?_, ?_, ?_⟩
  · simp
  · simp
  · have e : (fun q : unitInterval × TotalSpace ℝ (Bundle.Trivial B ℝ) =>
        (scale B ((1 - (q.1 : ℝ)) * c + q.1 * c') (lineMap_ne_zero h q.1)).toTrivialization q.2) =
        fun q => ((Bundle.Trivial.homeomorphProd B ℝ q.2).1,
          ((1 - (q.1 : ℝ)) * c + q.1 * c') * (Bundle.Trivial.homeomorphProd B ℝ q.2).2) := by
      funext q
      rfl
    rw [e]
    have hp : Continuous fun q : unitInterval × TotalSpace ℝ (Bundle.Trivial B ℝ) =>
        Bundle.Trivial.homeomorphProd B ℝ q.2 :=
      (Bundle.Trivial.homeomorphProd B ℝ).continuous.comp continuous_snd
    have ht : Continuous fun q : unitInterval × TotalSpace ℝ (Bundle.Trivial B ℝ) =>
        (q.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    exact (continuous_fst.comp hp).prodMk
      ((((continuous_const.sub ht).mul continuous_const).add (ht.mul continuous_const)).mul
        (continuous_snd.comp hp))

/-- The fibre coordinate of a trivialization. -/
theorem fiberEquiv_apply {R B F : Type*} [Semiring R] [TopologicalSpace B]
    [TopologicalSpace F] [AddCommMonoid F] [Module R F] {E : B → Type*}
    [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommMonoid (E x)] [∀ x, Module R (E x)]
    (φ : Bundle.Framing R F E) (b : B) (v : E b) :
    fiberEquiv φ b v = (φ.toTrivialization ⟨b, v⟩).2 :=
  rfl

/-- The inverses of linear automorphisms of `ℝⁿ` depend continuously on their values at the
standard basis. -/
theorem continuousAt_symm_apply {n : ℕ} {X : Type*} [TopologicalSpace X] {x : X}
    {L : X → (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)} {v : X → Fin n → ℝ}
    (hL : ∀ i, ContinuousAt (fun y => L y (Pi.single i 1)) x) (hv : ContinuousAt v x) :
    ContinuousAt (fun y => (L y).symm (v y)) x := by
  let M : X → Matrix (Fin n) (Fin n) ℝ := fun y => LinearMap.toMatrix' (L y).toLinearMap
  have h1 : ∀ y, LinearMap.toMatrix' (L y).symm.toLinearMap * M y = 1 := fun y => by
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.symm_comp, LinearMap.toMatrix'_id]
  have hM : ContinuousAt M x := continuousAt_pi.2 fun j => continuousAt_pi.2 fun i => by
    simp only [M, LinearMap.toMatrix'_apply]
    exact (continuous_apply j).continuousAt.comp (hL i)
  have hi : ContinuousAt (fun y => (M y)⁻¹) x :=
    (continuousAt_matrix_inv _ (by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (Matrix.isUnit_det_of_left_inverse (h1 x)).ne_zero)).comp hM
  have hm : Continuous fun q : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) => q.1.mulVec q.2 :=
    continuous_fst.matrix_mulVec continuous_snd
  refine (hm.continuousAt.comp (hi.prodMk hv)).congr (Filter.Eventually.of_forall fun y => ?_)
  change ((M y)⁻¹).mulVec (v y) = _
  rw [Matrix.inv_eq_left_inv (h1 y), LinearMap.toMatrix'_mulVec]
  rfl

/-- Trivializations in a family depend jointly continuously on the parameter and the point of
the total space exactly when the vectors of their frames depend jointly continuously on the
parameter and the point of the base. -/
theorem continuous_family_iff_continuous_frame {n : ℕ} {B : Type*} [TopologicalSpace B]
    {E : B → Type*} [TopologicalSpace (TotalSpace (Fin n → ℝ) E)] [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle (Fin n → ℝ) E]
    [VectorBundle ℝ (Fin n → ℝ) E] {T : Type*} [TopologicalSpace T]
    (H : T → Bundle.Framing ℝ (Fin n → ℝ) E) :
    (Continuous fun q : T × TotalSpace (Fin n → ℝ) E => (H q.1).toTrivialization q.2) ↔
      ∀ i, Continuous fun q : T × B =>
        (⟨q.2, frame (H q.1) q.2 i⟩ : TotalSpace (Fin n → ℝ) E) := by
  classical
  have hframe : ∀ t b i, (fiberEquiv (H t) b).symm (Pi.single i 1) = frame (H t) b i :=
    fun t b i => by rw [frame, Module.Basis.map_apply, Pi.basisFun_apply]
  have hπ : Continuous (TotalSpace.proj : TotalSpace (Fin n → ℝ) E → B) :=
    FiberBundle.continuous_proj (Fin n → ℝ) E
  constructor
  · intro hH i
    refine continuous_iff_continuousAt.2 fun q₀ =>
      (FiberBundle.continuousAt_totalSpace (Fin n → ℝ) _).2 ⟨continuous_snd.continuousAt, ?_⟩
    set e := trivializationAt (Fin n → ℝ) E q₀.2
    let L : T × B → (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := fun q =>
      if hq : q.2 ∈ e.baseSet then
        (e.linearEquivAt ℝ q.2 hq).symm.trans (fiberEquiv (H q.1) q.2)
      else LinearEquiv.refl ℝ _
    have hnhds : ∀ᶠ q in nhds q₀, q.2 ∈ e.baseSet := continuous_snd.continuousAt.preimage_mem_nhds
      (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ _))
    have hcol : ∀ j, ContinuousAt (fun q => L q (Pi.single j 1)) q₀ := fun j => by
      have he : ContinuousAt (fun q : T × B =>
          e.toOpenPartialHomeomorph.symm (q.2, Pi.single j 1)) q₀ :=
        (e.toOpenPartialHomeomorph.continuousAt_symm
          (e.mem_target.2 (mem_baseSet_trivializationAt _ _ _))).comp
          (f := fun q : T × B => (q.2, (Pi.single j 1 : Fin n → ℝ)))
          (continuous_snd.continuousAt.prodMk continuousAt_const)
      refine ((hH.continuousAt.comp (f := fun q : T × B =>
        (q.1, e.toOpenPartialHomeomorph.symm (q.2, Pi.single j 1)))
          (continuous_fst.continuousAt.prodMk he)).snd).congr ?_
      filter_upwards [hnhds] with q hq
      simp only [L, dif_pos hq, LinearEquiv.trans_apply, fiberEquiv_apply, Function.comp_apply]
      rw [← e.mk_symm hq]
      rfl
    refine (continuousAt_symm_apply hcol (continuousAt_const (y := Pi.single i 1))).congr ?_
    filter_upwards [hnhds] with q hq
    simp only [L, dif_pos hq, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
      LinearEquiv.symm_symm, hframe]
    rfl
  · intro hF
    refine continuous_iff_continuousAt.2 fun q₀ => ContinuousAt.congr
      (f := fun q => (q.2.proj, fiberEquiv (H q.1) q.2.proj q.2.2))
      ((hπ.comp continuous_snd).continuousAt.prodMk ?_)
      (Filter.Eventually.of_forall fun q => Prod.ext (toTrivialization_fst _ _).symm rfl)
    set e := trivializationAt (Fin n → ℝ) E q₀.2.proj
    let L : T × TotalSpace (Fin n → ℝ) E → (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := fun q =>
      if hq : q.2.proj ∈ e.baseSet then
        (fiberEquiv (H q.1) q.2.proj).symm.trans (e.linearEquivAt ℝ q.2.proj hq)
      else LinearEquiv.refl ℝ _
    have hnhds : ∀ᶠ q in nhds q₀, q.2.proj ∈ e.baseSet :=
      (hπ.comp continuous_snd).continuousAt.preimage_mem_nhds
        (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ _))
    have hcol : ∀ j, ContinuousAt (fun q => L q (Pi.single j 1)) q₀ := fun j => by
      have hmem : (⟨q₀.2.proj, frame (H q₀.1) q₀.2.proj j⟩ : TotalSpace (Fin n → ℝ) E) ∈ e.source :=
        e.mem_source.2 (mem_baseSet_trivializationAt _ _ _)
      refine ((e.continuousOn.continuousAt (e.open_source.mem_nhds hmem)).comp
          (f := fun q : T × TotalSpace (Fin n → ℝ) E =>
            (⟨q.2.proj, frame (H q.1) q.2.proj j⟩ : TotalSpace (Fin n → ℝ) E))
          ((hF j).comp (continuous_fst.prodMk (hπ.comp continuous_snd))).continuousAt).snd.congr ?_
      filter_upwards [hnhds] with q hq
      simp only [L, dif_pos hq, LinearEquiv.trans_apply, hframe]
      rfl
    have he : ContinuousAt (fun q : T × TotalSpace (Fin n → ℝ) E => (e q.2).2) q₀ :=
      ((e.continuousOn.continuousAt (e.open_source.mem_nhds (e.mem_source.2
        (mem_baseSet_trivializationAt _ _ _)))).comp continuous_snd.continuousAt).snd
    refine (continuousAt_symm_apply hcol he).congr ?_
    filter_upwards [hnhds] with q hq
    simp only [L, dif_pos hq, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
      LinearEquiv.symm_symm]
    exact congrArg _ ((e.linearEquivAt ℝ q.2.proj hq).symm_apply_apply q.2.2)

/-- Two trivializations of a real bundle of rank `n` are homotopic exactly when a family of
frames of sections, continuous in the parameter and the point of the base together, joins their
frames. -/
theorem cls_eq_cls_iff_exists_frames {n : ℕ} {B : Type*} [TopologicalSpace B]
    {E : B → Type*} [TopologicalSpace (TotalSpace (Fin n → ℝ) E)] [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle (Fin n → ℝ) E]
    [VectorBundle ℝ (Fin n → ℝ) E] (φ ψ : Bundle.Framing ℝ (Fin n → ℝ) E) :
    cls φ = cls ψ ↔ ∃ β : unitInterval → ∀ b, Module.Basis (Fin n) ℝ (E b),
      (∀ b i, β 0 b i = frame φ b i) ∧ (∀ b i, β 1 b i = frame ψ b i) ∧
      ∀ i, Continuous fun q : unitInterval × B =>
        (⟨q.2, β q.1 q.2 i⟩ : TotalSpace (Fin n → ℝ) E) := by
  rw [cls_eq_cls_iff]
  constructor
  · rintro ⟨H, rfl, rfl, hH⟩
    exact ⟨fun t => frame (H t), fun _ _ => rfl, fun _ _ => rfl,
      (continuous_family_iff_continuous_frame H).1 hH⟩
  · rintro ⟨β, h₀, h₁, hβ⟩
    have hex : ∀ t, ∃! χ : Bundle.Framing ℝ (Fin n → ℝ) E, ∀ b i, frame χ b i = β t b i :=
      fun t => existsUnique_framing_frame_eq (β t) fun i =>
        (hβ i).comp (continuous_const.prodMk continuous_id)
    choose H hH huniq using hex
    refine ⟨H, (huniq 0 φ fun b i => (h₀ b i).symm).symm,
      (huniq 1 ψ fun b i => (h₁ b i).symm).symm,
      (continuous_family_iff_continuous_frame H).2 fun i => ?_⟩
    simpa only [hH] using hβ i

/-- Over a nonempty base the trivializations `(b, v) ↦ (b, v)` and `(b, v) ↦ (b, -v)` of the
trivial line bundle give different framings: along a family joining them the coefficient of
the vector `1` of a fibre would pass through `0`. -/
theorem cls_scale_one_ne_cls_scale_neg_one (B : Type*) [TopologicalSpace B] [Nonempty B] :
    cls (scale B 1 one_ne_zero) ≠ cls (scale B (-1) (neg_ne_zero.2 one_ne_zero)) := by
  intro h
  obtain ⟨H, h0, h1, hH⟩ := (cls_eq_cls_iff _ _).1 h
  obtain ⟨b⟩ := ‹Nonempty B›
  let f : unitInterval → ℝ := fun t =>
    ((H t).toTrivialization (⟨b, (1 : ℝ)⟩ : TotalSpace ℝ (Bundle.Trivial B ℝ))).2
  have hf : Continuous f :=
    continuous_snd.comp (hH.comp (Continuous.prodMk_left
      (⟨b, (1 : ℝ)⟩ : TotalSpace ℝ (Bundle.Trivial B ℝ))))
  have f0 : f 0 = 1 := by simp [f, h0, scale_apply]
  have f1 : f 1 = -1 := by simp [f, h1, scale_apply]
  obtain ⟨t, ht⟩ := intermediate_value_univ 1 0 hf (show (0 : ℝ) ∈ Icc (f 1) (f 0) by
    rw [f0, f1]; constructor <;> norm_num)
  have h2 : fiberEquiv (H t) b (1 : ℝ) = 0 := ht
  rw [LinearEquiv.map_eq_zero_iff] at h2
  exact one_ne_zero h2

/-- Over a point the trivial line bundle has exactly two framings, the classes of the identity
and of `v ↦ -v`: the two components of `GL(1, ℝ)`. -/
theorem card_homotopyClass_trivial_punit :
    Nat.card (Bundle.Framing.HomotopyClass ℝ ℝ (Bundle.Trivial PUnit ℝ)) = 2 := by
  rw [Nat.card_eq_two_iff]
  refine ⟨_, _, cls_scale_one_ne_cls_scale_neg_one PUnit, ?_⟩
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨φ, rfl⟩ := exists_cls_eq x
  set c : ℝ := fiberEquiv φ PUnit.unit (1 : ℝ) with hc
  have hc0 : c ≠ 0 := fun h0 => one_ne_zero ((LinearEquiv.map_eq_zero_iff _).1 h0)
  have e1 : cls φ = cls (scale PUnit c hc0) := by
    refine cls_eq_of_toTrivialization_eq _ _ ?_
    rintro ⟨b, v⟩
    refine Prod.ext (toTrivialization_fst φ _) ?_
    show (φ.toTrivialization ⟨b, v⟩).2 = c * v
    have := toTrivialization_smul φ b v (1 : ℝ)
    rw [smul_eq_mul, mul_one] at this
    rw [this, hc, fiberEquiv_apply, smul_eq_mul, mul_comm]
  rcases lt_or_gt_of_ne hc0 with h | h
  · right
    rw [mem_singleton_iff, e1]
    exact cls_scale_eq_of_mul_pos PUnit c (-1) hc0 _ (by nlinarith)
  · left
    rw [e1]
    exact cls_scale_eq_of_mul_pos PUnit c 1 hc0 _ (by nlinarith)

/-! ### The frame bundle -/

/-- The point `(b, f)` of the frame bundle: a point `b` of the base and a frame `f` of the fibre
over it, a linear isomorphism `ℝⁿ ≃ E_b`. -/
def framePoint {B : Type*} [TopologicalSpace B] {n : ℕ} (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (E : B → Type*)
    [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
    (h : Module.finrank ℝ F = n) (b : B) (f : (Fin n → ℝ) ≃ₗ[ℝ] E b) :
    (Bundle.frameBundle F E h).E :=
  ⟨b, f⟩

/-- The frame of `ℝⁿ` with matrix `g`: the linear isomorphism `v ↦ g v`, whose value at the
`i`-th standard basis vector is the `i`-th column of `g`. -/
noncomputable def matrixFrame {n : ℕ} (g : GL (Fin n) ℝ) : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
  LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ _ (Matrix.GeneralLinearGroup.toLin g)

/-- The frame with matrix `g` is multiplication by `g`. -/
theorem matrixFrame_apply {n : ℕ} (g : GL (Fin n) ℝ) (v : Fin n → ℝ) :
    matrixFrame g v = (g : Matrix (Fin n) (Fin n) ℝ).mulVec v :=
  rfl

/-- The `i`-th vector of the frame with matrix `g` is the `i`-th column of `g`. -/
theorem matrixFrame_single {n : ℕ} (g : GL (Fin n) ℝ) (i j : Fin n) :
    matrixFrame g (Pi.single i 1) j = g j i := by
  rw [matrixFrame_apply, Matrix.mulVec_single_one]
  rfl

/-- The projection of the frame bundle sends `(b, f)` to `b`. -/
theorem frameBundle_proj_framePoint {B : Type*} [TopologicalSpace B] {n : ℕ} (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (E : B → Type*)
    [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
    (h : Module.finrank ℝ F = n) (b : B) (f : (Fin n → ℝ) ≃ₗ[ℝ] E b) :
    (Bundle.frameBundle F E h).proj (framePoint F E h b f) = b :=
  rfl

/-- The fibre of the frame bundle over `b` is the set of ordered bases of the fibre `E_b`: a
basis `β` is the point `(b, f)` with `f e_i = β_i`. -/
theorem frameBundle_fibre {B : Type*} [TopologicalSpace B] {n : ℕ} (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (E : B → Type*)
    [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
    (h : Module.finrank ℝ F = n) (b : B) :
    (Bundle.frameBundle F E h).proj ⁻¹' {b} =
      range fun β : Module.Basis (Fin n) ℝ (E b) => framePoint F E h b β.equivFun.symm := by
  ext p
  constructor
  · rintro (rfl : p.1 = b)
    refine ⟨Module.Basis.ofEquivFun p.2.symm, ?_⟩
    obtain ⟨b, f⟩ := p
    change (⟨b, _⟩ : TotalSpace _ _) = ⟨b, f⟩
    congr 1
  · rintro ⟨β, rfl⟩
    rfl

/-- Distinct bases of a fibre are distinct points of the frame bundle. -/
theorem framePoint_basis_injective {B : Type*} [TopologicalSpace B] {n : ℕ} (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (E : B → Type*)
    [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
    (h : Module.finrank ℝ F = n) (b : B) :
    Function.Injective fun β : Module.Basis (Fin n) ℝ (E b) =>
      framePoint F E h b β.equivFun.symm := by
  intro β β' hβ
  have h2 : β.equivFun.symm = β'.equivFun.symm := eq_of_heq (TotalSpace.mk.inj hβ).2
  apply Module.Basis.eq_of_apply_eq
  intro i
  have := congrArg (fun f => f (Pi.single i 1)) h2
  simpa using this

/-- Every fibre has a frame: the projection of the frame bundle is surjective. -/
theorem frameBundle_proj_surjective {B : Type*} [TopologicalSpace B] {n : ℕ} (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (E : B → Type*)
    [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
    (h : Module.finrank ℝ F = n) : Function.Surjective (Bundle.frameBundle F E h).proj :=
  fun b => ⟨⟨b, Bundle.FrameBundle.Frame.default (Bundle.FrameBundle.modelEquiv F h) E b⟩, rfl⟩

/-- The group `GL(n, ℝ)` acts on the frame bundle on the right, by precomposition: the frame
`f · g` is `v ↦ f (g v)`. -/
theorem smul_framePoint {B : Type*} [TopologicalSpace B] {n : ℕ} (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (E : B → Type*)
    [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
    (h : Module.finrank ℝ F = n) (b : B) (f : (Fin n → ℝ) ≃ₗ[ℝ] E b) (g : GL (Fin n) ℝ) :
    op g • framePoint F E h b f = framePoint F E h b ((matrixFrame g).trans f) :=
  rfl

/-- In terms of bases: the `i`-th vector of the frame `f · g` is `∑ⱼ gⱼᵢ fⱼ`. -/
theorem smul_framePoint_single {B : Type*} [TopologicalSpace B] {n : ℕ} (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (E : B → Type*)
    [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
    (h : Module.finrank ℝ F = n) (b : B) (f : (Fin n → ℝ) ≃ₗ[ℝ] E b) (g : GL (Fin n) ℝ)
    (i : Fin n) :
    (op g • framePoint F E h b f).2 (Pi.single i 1) = ∑ j, g j i • f (Pi.single j 1) := by
  change f (matrixFrame g (Pi.single i 1)) = _
  have h2 : matrixFrame g (Pi.single i 1) = ∑ j, g j i • (Pi.single j 1 : Fin n → ℝ) := by
    ext k
    rw [matrixFrame_single]
    simp [Finset.sum_apply, Pi.single_apply]
  rw [h2, map_sum]
  simp

/-- The action on each fibre is simply transitive: two frames of the same fibre differ by
exactly one matrix. -/
theorem existsUnique_smul_framePoint_eq {B : Type*} [TopologicalSpace B] {n : ℕ} (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (E : B → Type*)
    [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
    (h : Module.finrank ℝ F = n) (b : B) (f f' : (Fin n → ℝ) ≃ₗ[ℝ] E b) :
    ∃! g : GL (Fin n) ℝ, op g • framePoint F E h b f = framePoint F E h b f' := by
  have key : ∀ g : GL (Fin n) ℝ, op g • framePoint F E h b f = framePoint F E h b f' ↔
      g = Bundle.FrameBundle.toGL n (f'.trans f.symm) := by
    intro g
    rw [smul_framePoint]
    constructor
    · intro hg
      have h2 : (matrixFrame g).trans f = f' := eq_of_heq (TotalSpace.mk.inj hg).2
      have h3 : matrixFrame g = (Bundle.FrameBundle.toGL n).symm g := rfl
      rw [← h2, LinearEquiv.trans_assoc, LinearEquiv.self_trans_symm, LinearEquiv.trans_refl,
        h3, MulEquiv.apply_symm_apply]
    · rintro rfl
      have h3 : matrixFrame (Bundle.FrameBundle.toGL n (f'.trans f.symm)) =
          (Bundle.FrameBundle.toGL n).symm (Bundle.FrameBundle.toGL n (f'.trans f.symm)) := rfl
      rw [h3, MulEquiv.symm_apply_apply, LinearEquiv.trans_assoc, LinearEquiv.symm_trans_self,
        LinearEquiv.trans_refl]
  exact ⟨_, (key _).2 rfl, fun g hg => (key g).1 hg⟩

/-- The fibre `E_b` is the quotient of `F(E)_b × ℝⁿ` by `GL(n, ℝ)`, as in the associated bundle
`F(E) ×_{GL(n, ℝ)} ℝⁿ`: the frames `f`, `f'` take the same value at `v`, `w` exactly when
`(f', w) = (f · g, g⁻¹ v)` for a matrix `g`. -/
theorem apply_eq_apply_iff_exists_smul_framePoint {B : Type*} [TopologicalSpace B] {n : ℕ}
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (E : B → Type*) [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
    (h : Module.finrank ℝ F = n) (b : B) (f f' : (Fin n → ℝ) ≃ₗ[ℝ] E b) (v w : Fin n → ℝ) :
    f v = f' w ↔ ∃ g : GL (Fin n) ℝ,
      op g • framePoint F E h b f = framePoint F E h b f' ∧ v = matrixFrame g w := by
  obtain ⟨g, hg, huniq⟩ := existsUnique_smul_framePoint_eq F E h b f f'
  have h2 : (matrixFrame g).trans f = f' := eq_of_heq (TotalSpace.mk.inj hg).2
  have h3 : ∀ u, f' u = f (matrixFrame g u) := fun u => by rw [← h2]; rfl
  constructor
  · intro hvw
    refine ⟨g, hg, f.injective ?_⟩
    rw [hvw, h3]
  · rintro ⟨g', hg', rfl⟩
    rw [huniq g' hg', h3]

/-! ### The topology of the frame bundle -/

section

open Filter Topology

/-- The vectors of a frame: the map `F(E) → B × Eⁿ` that sends `(b, f)` to `b` and the `n`
points `f e₁, …, f eₙ` of the total space of `E`. -/
def frameVectors {B : Type*} [TopologicalSpace B] {n : ℕ} (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (E : B → Type*)
    [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
    (h : Module.finrank ℝ F = n) (p : (Bundle.frameBundle F E h).E) :
    B × (Fin n → TotalSpace F E) :=
  (p.1, fun i => ⟨p.1, p.2 (Pi.single i 1)⟩)

/-- The topology of the frame bundle is the one induced from `B × Eⁿ` by the vectors of the
frames. In particular it does not depend on the basis of the model fibre used to build it. -/
theorem isInducing_frameVectors {B : Type*} [TopologicalSpace B] {n : ℕ} (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (E : B → Type*)
    [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
    (h : Module.finrank ℝ F = n) : Topology.IsInducing (frameVectors F E h) := by
  let σ := Bundle.FrameBundle.modelEquiv F h
  let : TopologicalSpace (TotalSpace (GL (Fin n) ℝ) (Bundle.FrameBundle.Frame n E)) :=
    Bundle.FrameBundle.totalSpaceTopology σ E
  have hσ : Continuous σ := LinearMap.continuous_of_finiteDimensional σ.toLinearMap
  have hσ' : Continuous σ.symm := LinearMap.continuous_of_finiteDimensional σ.symm.toLinearMap
  rw [isInducing_iff_nhds]
  intro p₀
  let e := trivializationAt F E p₀.1
  let T := Bundle.FrameBundle.triv σ E e
  have hb₀ : p₀.1 ∈ e.baseSet := mem_baseSet_trivializationAt F E p₀.1
  have hp₀ : p₀ ∈ T.source := T.mem_source.2 hb₀
  -- the matrix of a frame in the chart, read off its vectors
  have hT : ∀ (p : TotalSpace (GL (Fin n) ℝ) (Bundle.FrameBundle.Frame n E)), p.1 ∈ e.baseSet →
      ∀ i j, ((T p).2 : Matrix (Fin n) (Fin n) ℝ) j i =
        σ (e ⟨p.1, p.2 (Pi.single i 1)⟩).2 j := by
    intro p hb i j
    have h1 : T p = (p.1, Bundle.FrameBundle.chart σ e hb p.2) :=
      Bundle.FrameBundle.pretriv_apply σ E e hb p.2
    rw [h1]
    change ((Bundle.FrameBundle.toGL n _ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) j i = _
    rw [Bundle.FrameBundle.coe_toGL, LinearMap.toMatrix'_apply]
    rfl
  have hS : T.source ∈ 𝓝 p₀ := T.open_source.mem_nhds hp₀
  -- the vectors of a frame depend continuously on the frame
  have hcont : ContinuousAt (frameVectors F E h) p₀ := by
    refine ContinuousAt.prodMk ?_ (continuousAt_pi.2 fun i => ?_)
    · exact (T.continuousOn.continuousAt hS).fst
    · have h3 : ContinuousOn (fun p : TotalSpace (GL (Fin n) ℝ) (Bundle.FrameBundle.Frame n E) =>
          e.toOpenPartialHomeomorph.symm
            ((T p).1, σ.symm fun j => ((T p).2 : Matrix (Fin n) (Fin n) ℝ) j i)) T.source := by
        refine e.toOpenPartialHomeomorph.continuousOn_symm.comp
          (T.continuousOn.fst.prodMk (hσ'.comp_continuousOn (continuousOn_pi.2 fun j => ?_))) ?_
        · exact (Units.continuous_val.matrix_elem j i).comp_continuousOn T.continuousOn.snd
        · intro p hp
          exact e.target_eq ▸ ⟨T.mem_source.1 hp, mem_univ _⟩
      refine (h3.continuousAt hS).congr ?_
      filter_upwards [hS] with p hp
      have hb : p.1 ∈ e.baseSet := T.mem_source.1 hp
      have h4 : (fun j => ((T p).2 : Matrix (Fin n) (Fin n) ℝ) j i) =
          σ (e ⟨p.1, p.2 (Pi.single i 1)⟩).2 := funext fun j => hT p hb i j
      have h5 : ((T p).1, (e ⟨p.1, p.2 (Pi.single i 1)⟩).2) = e ⟨p.1, p.2 (Pi.single i 1)⟩ :=
        Prod.ext (e.coe_fst' (x := ⟨p.1, p.2 (Pi.single i 1)⟩) hb).symm rfl
      rw [h4, σ.symm_apply_apply, h5]
      exact e.toOpenPartialHomeomorph.left_inv (e.mem_source.2 hb)
  have hsrc : T.source ∈ comap (frameVectors F E h) (𝓝 (frameVectors F E h p₀)) :=
    ⟨e.baseSet ×ˢ univ, (e.open_baseSet.prod isOpen_univ).mem_nhds ⟨hb₀, mem_univ _⟩,
      fun p hp => T.mem_source.2 hp.1⟩
  refine le_antisymm hcont.tendsto.le_comap (le_of_le_of_eq (le_inf ?_ (le_principal_iff.2 hsrc))
    (T.toOpenPartialHomeomorph.nhds_eq_comap_inf_principal hp₀).symm)
  -- the matrix of a frame in the chart is a continuous function of its vectors
  let M : B × (Fin n → TotalSpace F E) → Matrix (Fin n) (Fin n) ℝ :=
    fun q j i => σ (e (q.2 i)).2 j
  have hM : ContinuousAt M (frameVectors F E h p₀) := by
    refine continuousAt_pi.2 fun j => continuousAt_pi.2 fun i => ?_
    have h6 : ContinuousAt e ((frameVectors F E h p₀).2 i) :=
      e.toOpenPartialHomeomorph.continuousAt (e.mem_source.2 hb₀)
    have h6' : ContinuousAt (fun q : B × (Fin n → TotalSpace F E) => (e (q.2 i)).2)
        (frameVectors F E h p₀) :=
      (ContinuousAt.comp (f := fun q : B × (Fin n → TotalSpace F E) => q.2 i) h6
        ((continuous_apply i).continuousAt.comp continuous_snd.continuousAt)).snd
    exact ContinuousAt.comp (g := fun v : F => σ v j) ((continuous_apply j).comp hσ).continuousAt
      h6'
  have hMT : ∀ p : TotalSpace (GL (Fin n) ℝ) (Bundle.FrameBundle.Frame n E), p ∈ T.source →
      M (frameVectors F E h p) = ((T p).2 : Matrix (Fin n) (Fin n) ℝ) := fun p hp =>
    funext fun j => funext fun i => (hT p (T.mem_source.1 hp) i j).symm
  have hval : Tendsto (fun p => ((T p).2 : Matrix (Fin n) (Fin n) ℝ))
      (comap (frameVectors F E h) (𝓝 (frameVectors F E h p₀)))
      (𝓝 ((T p₀).2 : Matrix (Fin n) (Fin n) ℝ)) := by
    have h7 := hM.tendsto.comp (tendsto_comap (f := frameVectors F E h))
    rw [hMT p₀ hp₀] at h7
    exact h7.congr' (eventually_of_mem hsrc hMT)
  have hinv : Tendsto (fun p => (((T p).2⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ))
      (comap (frameVectors F E h) (𝓝 (frameVectors F E h p₀)))
      (𝓝 (((T p₀).2⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) := by
    have hdet : ((T p₀).2 : Matrix (Fin n) (Fin n) ℝ).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).1 (T p₀).2.isUnit).ne_zero
    have h8 : ContinuousAt Inv.inv ((T p₀).2 : Matrix (Fin n) (Fin n) ℝ) :=
      continuousAt_matrix_inv _ (by
        rw [Ring.inverse_eq_inv']
        exact continuousAt_inv₀ hdet)
    simp only [Matrix.coe_units_inv]
    exact h8.tendsto.comp hval
  have h1 : Tendsto (fun p => (T p).1)
      (comap (frameVectors F E h) (𝓝 (frameVectors F E h p₀))) (𝓝 (T p₀).1) :=
    (continuous_fst.tendsto (frameVectors F E h p₀)).comp tendsto_comap
  have h2 : Tendsto (fun p => (T p).2)
      (comap (frameVectors F E h) (𝓝 (frameVectors F E h p₀))) (𝓝 (T p₀).2) := by
    rw [Units.isEmbedding_embedProduct.isInducing.tendsto_nhds_iff]
    exact hval.prodMk_nhds ((continuous_op.tendsto _).comp hinv)
  exact tendsto_iff_comap.1 (h1.prodMk_nhds h2)

/-- A map into the frame bundle is continuous exactly when the base point and the `n` vectors
of its frames depend continuously on the parameter. -/
theorem continuous_iff_frameVectors {B : Type*} [TopologicalSpace B] {n : ℕ} (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (E : B → Type*)
    [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
    (h : Module.finrank ℝ F = n) {X : Type*} [TopologicalSpace X]
    (s : X → (Bundle.frameBundle F E h).E) :
    Continuous s ↔ Continuous (fun x => (Bundle.frameBundle F E h).proj (s x)) ∧
      ∀ i : Fin n, Continuous fun x => (⟨(s x).1, (s x).2 (Pi.single i 1)⟩ : TotalSpace F E) := by
  rw [(isInducing_frameVectors F E h).continuous_iff]
  exact ⟨fun hc => ⟨hc.fst, fun i => (continuous_apply i).comp hc.snd⟩,
    fun hc => hc.1.prodMk (continuous_pi hc.2)⟩

end

/-! ### The frame bundle of a trivial bundle -/

/-- Over a bundle with a global chart the frame bundle is the trivial principal bundle: it is
homeomorphic to `B × GL(n, ℝ)` over `B`, compatibly with the right actions. -/
theorem frameBundle_exists_homeomorph {B : Type*} [TopologicalSpace B] {n : ℕ} (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (E : B → Type*)
    [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
    (h : Module.finrank ℝ F = n) (b₀ : B) (hU : (trivializationAt F E b₀).baseSet = univ) :
    ∃ Φ : (Bundle.frameBundle F E h).E ≃ₜ B × GL (Fin n) ℝ,
      (∀ p, (Φ p).1 = (Bundle.frameBundle F E h).proj p) ∧
      ∀ (g : GL (Fin n) ℝ) (p : (Bundle.frameBundle F E h).E),
        Φ (op g • p) = ((Φ p).1, (Φ p).2 * g) := by
  let : TopologicalSpace (TotalSpace (GL (Fin n) ℝ) (Bundle.FrameBundle.Frame n E)) :=
    Bundle.FrameBundle.totalSpaceTopology (Bundle.FrameBundle.modelEquiv F h) E
  let T := Bundle.FrameBundle.triv (Bundle.FrameBundle.modelEquiv F h) E (trivializationAt F E b₀)
  have hT : T.baseSet = univ := hU
  have hs : T.source = univ := by rw [T.source_eq, hT, preimage_univ]
  have ht : T.target = univ := by rw [T.target_eq, hT, univ_prod_univ]
  refine ⟨T.toOpenPartialHomeomorph.toHomeomorphOfSourceEqUnivTargetEqUniv hs ht,
    fun p => T.coe_fst (hs ▸ mem_univ p), fun g p => ?_⟩
  have hp : p.1 ∈ (trivializationAt F E b₀).baseSet := hU ▸ mem_univ _
  have := Bundle.FrameBundle.pretriv_smul (Bundle.FrameBundle.modelEquiv F h) E
    (trivializationAt F E b₀) p hp g
  exact this.trans (Prod.ext (T.coe_fst (hs ▸ mem_univ p)).symm rfl)

/-- The frame bundle of the trivial bundle `B × ℝⁿ` is `B × GL(n, ℝ)`: a homeomorphism that
sends the frame with matrix `g` over `b` to `(b, c g)`, for a fixed matrix `c`. -/
theorem frameBundle_trivial_exists_homeomorph (B : Type*) [TopologicalSpace B] (n : ℕ)
    (h : Module.finrank ℝ (Fin n → ℝ) = n) :
    ∃ (Φ : (Bundle.frameBundle (Fin n → ℝ) (Bundle.Trivial B (Fin n → ℝ)) h).E ≃ₜ
        B × GL (Fin n) ℝ) (c : GL (Fin n) ℝ), ∀ (b : B) (g : GL (Fin n) ℝ),
      Φ (framePoint (Fin n → ℝ) (Bundle.Trivial B (Fin n → ℝ)) h b (matrixFrame g)) =
        (b, c * g) := by
  let σ := Bundle.FrameBundle.modelEquiv (Fin n → ℝ) h
  let := Bundle.FrameBundle.totalSpaceTopology σ (Bundle.Trivial B (Fin n → ℝ))
  have : MemTrivializationAtlas (Bundle.Trivial.trivialization B (Fin n → ℝ)) :=
    ⟨Set.mem_singleton _⟩
  let T := Bundle.FrameBundle.triv σ (Bundle.Trivial B (Fin n → ℝ))
    (Bundle.Trivial.trivialization B (Fin n → ℝ))
  have hT : T.baseSet = univ := rfl
  have hs : T.source = univ := by rw [T.source_eq, hT, preimage_univ]
  have ht : T.target = univ := by rw [T.target_eq, hT, univ_prod_univ]
  refine ⟨T.toOpenPartialHomeomorph.toHomeomorphOfSourceEqUnivTargetEqUniv hs ht,
    Bundle.FrameBundle.toGL n σ, fun b g => ?_⟩
  have h1 := Bundle.FrameBundle.pretriv_apply σ (Bundle.Trivial B (Fin n → ℝ))
    (Bundle.Trivial.trivialization B (Fin n → ℝ)) (mem_univ b) (matrixFrame g)
  refine h1.trans (Prod.ext rfl ?_)
  change Bundle.FrameBundle.toGL n ((matrixFrame g).trans _) = _
  have h2 : ((Bundle.Trivial.trivialization B (Fin n → ℝ)).linearEquivAt ℝ b (mem_univ b)).trans σ
      = σ := LinearEquiv.ext fun v => rfl
  rw [h2]
  have h3 : (matrixFrame g).trans σ = σ * (Bundle.FrameBundle.toGL n).symm g := rfl
  rw [h3, map_mul, MulEquiv.apply_symm_apply]

/-- A field of frames of the trivial bundle is continuous, as a section of the frame bundle,
exactly when its matrix depends continuously on the point. -/
theorem continuous_framePoint_trivial_iff (B : Type*) [TopologicalSpace B] (n : ℕ)
    (h : Module.finrank ℝ (Fin n → ℝ) = n) (A : B → GL (Fin n) ℝ) :
    Continuous (fun b =>
      framePoint (Fin n → ℝ) (Bundle.Trivial B (Fin n → ℝ)) h b (matrixFrame (A b))) ↔
      Continuous A := by
  obtain ⟨Φ, c, hΦ⟩ := frameBundle_trivial_exists_homeomorph B n h
  rw [← Φ.comp_continuous_iff]
  have h1 : (Φ ∘ fun b =>
      framePoint (Fin n → ℝ) (Bundle.Trivial B (Fin n → ℝ)) h b (matrixFrame (A b))) =
      fun b => (b, c * A b) := funext fun b => hΦ b (A b)
  rw [h1]
  constructor
  · intro hc
    have h2 : Continuous fun b => c⁻¹ * (c * A b) := continuous_const.mul hc.snd
    simpa using h2
  · intro hA
    exact continuous_id.prodMk (continuous_const.mul hA)

/-- The frame bundle of a finite-dimensional normed space `V`, the frame bundle of its tangent
bundle, is the trivial principal bundle `V × GL(n, ℝ)`. -/
theorem frameBundle_tangent_exists_homeomorph (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (n : ℕ) (h : Module.finrank ℝ V = n) :
    ∃ Φ : (Bundle.frameBundle V (TangentSpace (modelWithCornersSelf ℝ V) : V → Type _) h).E ≃ₜ
        V × GL (Fin n) ℝ,
      (∀ p, (Φ p).1 =
        (Bundle.frameBundle V (TangentSpace (modelWithCornersSelf ℝ V) : V → Type _) h).proj p) ∧
      ∀ (g : GL (Fin n) ℝ)
        (p : (Bundle.frameBundle V (TangentSpace (modelWithCornersSelf ℝ V) : V → Type _) h).E),
        Φ (op g • p) = ((Φ p).1, (Φ p).2 * g) :=
  frameBundle_exists_homeomorph V (TangentSpace (modelWithCornersSelf ℝ V) : V → Type _) h 0 rfl

end Bundle.Framing.Sanity
