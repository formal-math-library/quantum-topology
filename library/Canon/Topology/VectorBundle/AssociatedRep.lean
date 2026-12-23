import Canon.Topology.VectorBundle.Framing
import Canon.Topology.FiberBundle.Associated
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Bundle Set MulOpposite PrincipalBundle Topology
open scoped Matrix

noncomputable section

namespace Bundle.AssociatedRep

/-- A type synonym for `ℝᵏ = Fin k → ℝ` tagged by `ρ`. It is a device whose content lies in the
`DistribMulAction` instance below, `g • v = ρ(g) *ᵥ v`. `Bundle.associatedRep` uses it as model fibre
in forming the Borel construction `F(E) ×_ρ ℝᵏ`; by itself it is not that construction.
Here `ρ` is taken continuous where some treatments ask only for a homomorphism. For `ρ = id` one has
`g • v = g *ᵥ v`; see `Bundle.AssociatedRep.repSpace_id_smul`.
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p. 89.
See more: Freed, Differential geometry; Miller, Lectures on Algebraic Topology, Construction 55.4 and
following paragraph.
Catalogue: qt-con-vector-bundle-associated-to-a-representation. -/
def RepSpace {n k : ℕ} (_ρ : GL (Fin n) ℝ →ₜ* GL (Fin k) ℝ) : Type := Fin k → ℝ

variable {B : Type*} [TopologicalSpace B] {n k : ℕ} (F : Type*) [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] (E : B → Type*)
  [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  (h : Module.finrank ℝ F = n) (ρ : GL (Fin n) ℝ →ₜ* GL (Fin k) ℝ)

/-- The normed group `ℝᵏ` (sup norm).
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p. 89.
See more: Freed, Differential geometry; Miller, Lectures on Algebraic Topology, Construction 55.4 and
following paragraph.
Catalogue: qt-con-vector-bundle-associated-to-a-representation. -/
instance : NormedAddCommGroup (RepSpace ρ) := inferInstanceAs (NormedAddCommGroup (Fin k → ℝ))

/-- The real normed space `ℝᵏ`.
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p. 89.
See more: Miller, Lectures on Algebraic Topology (18.905/906), Construction 55.4 and following
paragraph; Freed, Differential geometry; Michor, Topics in Differential Geometry, 18.11.
Catalogue: qt-con-vector-bundle-associated-to-a-representation. -/
instance : NormedSpace ℝ (RepSpace ρ) := inferInstanceAs (NormedSpace ℝ (Fin k → ℝ))

/-- `ℝᵏ` is finite-dimensional.
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p. 89.
See more: Miller, Lectures on Algebraic Topology (18.905/906), Construction 55.4 and following
paragraph; Freed, Differential geometry; Michor, Topics in Differential Geometry, 18.11.
Catalogue: qt-con-vector-bundle-associated-to-a-representation. -/
instance : FiniteDimensional ℝ (RepSpace ρ) := inferInstanceAs (FiniteDimensional ℝ (Fin k → ℝ))

/-- `GL_n(ℝ)` acts on `ℝᵏ` through `ρ`: `g • v = ρ(g) v` (matrix times column vector).
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p. 89.
See more: Miller, Lectures on Algebraic Topology (18.905/906), Construction 55.4 and following
paragraph; Freed, Differential geometry; Michor, Topics in Differential Geometry, 18.11.
Catalogue: qt-con-vector-bundle-associated-to-a-representation. -/
instance : DistribMulAction (GL (Fin n) ℝ) (RepSpace ρ) where
  smul g v := ((ρ g : GL (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ) *ᵥ (v : Fin k → ℝ)
  one_smul v := (congrArg (fun M : Matrix (Fin k) (Fin k) ℝ => M *ᵥ (v : Fin k → ℝ))
    (congrArg Units.val (map_one ρ))).trans (Matrix.one_mulVec (v : Fin k → ℝ))
  mul_smul g g' v := (congrArg (fun M : Matrix (Fin k) (Fin k) ℝ => M *ᵥ (v : Fin k → ℝ))
    (congrArg Units.val (map_mul ρ g g'))).trans (Matrix.mulVec_mulVec (v : Fin k → ℝ) _ _).symm
  smul_zero _ := Matrix.mulVec_zero _
  smul_add _ v w := Matrix.mulVec_add _ (v : Fin k → ℝ) w

/-- The action of `GL_n(ℝ)` through `ρ` is `ℝ`-linear.
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p. 89.
See more: Miller, Lectures on Algebraic Topology (18.905/906), Construction 55.4 and following
paragraph; Freed, Differential geometry; Michor, Topics in Differential Geometry, 18.11.
Catalogue: qt-con-vector-bundle-associated-to-a-representation. -/
instance : SMulCommClass (GL (Fin n) ℝ) ℝ (RepSpace ρ) :=
  ⟨fun _ c v => Matrix.mulVec_smul _ c (v : Fin k → ℝ)⟩

/-- The action of `GL_n(ℝ)` on `ℝᵏ` through `ρ` is continuous, since `ρ` is.
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p. 89.
See more: Miller, Lectures on Algebraic Topology (18.905/906), Construction 55.4 and following
paragraph; Freed, Differential geometry; Michor, Topics in Differential Geometry, 18.11.
Catalogue: qt-con-vector-bundle-associated-to-a-representation. -/
instance : ContinuousSMul (GL (Fin n) ℝ) (RepSpace ρ) :=
  ⟨((Units.continuous_val.comp (map_continuous ρ)).comp continuous_fst).matrix_mulVec
    (continuous_snd : Continuous fun q : GL (Fin n) ℝ × (Fin k → ℝ) => q.2)⟩

/-- The *vector bundle associated to a representation* `ρ : GL_n(ℝ) → GL_k(ℝ)` (continuous) of a
real vector bundle `E → B` of rank `n`: its fibre over `b` consists of the points over `b` of the Borel
construction `F(E) ×_ρ ℝᵏ`, the quotient of `F(E) × ℝᵏ` by `(p·g, v) ∼ (p, ρ(g) v)`, where `F(E)`
denotes the frame bundle, on which `g ∈ GL_n(ℝ)` acts on the right by precomposition `f ↦ f ∘ g`.
Its vector bundle structure (fibre `ℝᵏ`) is given by the instances below.
It gives `F(E) ×_ρ ℝᵏ` as a family of fibres. Here `ρ` is taken continuous where the
source asks only for a homomorphism. The map `⟨b, z⟩ ↦ z.1` is a homeomorphism over `B` from
`TotalSpace (RepSpace ρ) (associatedRep F E h ρ)`, with the prebundle topology, onto
`(frameBundle F E h).Associated (RepSpace ρ)`, with the quotient topology
(`Bundle.AssociatedRep.isHomeomorph_totalSpace_val`).
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p. 89.
See more: Freed, Differential geometry; Miller, Lectures on Algebraic Topology, Construction 55.4 and
following paragraph.
Catalogue: qt-con-vector-bundle-associated-to-a-representation. -/
def _root_.Bundle.associatedRep (b : B) : Type _ :=
  {z : (frameBundle F E h).Associated (RepSpace ρ) // Associated.proj z = b}

/-- An auxiliary chart, not a standard definition, of `F(E) ×_ρ ℝᵏ → B` over the base set of
`trivializationAt F E x`: `[p, v] ↦ (π p, ρ(e_x(p)) v)`, with `e_x(p) ∈ GL_n(ℝ)` the frame `p`
read in that chart and in the chosen basis `FrameBundle.modelEquiv F h`, on which it depends.
Its values off the base set carry no meaning. It realises the usual associated-bundle construction for
`P = F(E)` and fibre `ℝᵏ` via `ρ`, with `ρ` taken continuous. The chart formula is
`Bundle.AssociatedRep.localTriv_cls`; the transition between the charts at `x` and `y` is `ρ` of
the frame-bundle transition (the step `key2` inside `vectorPrebundle`).
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p. 89.
See more: Freed, Differential geometry; Miller, Lectures on Algebraic Topology, Construction 55.4 and
following paragraph.
Catalogue: qt-con-vector-bundle-associated-to-a-representation. -/
def localTriv (x : B) :
    Trivialization (RepSpace ρ)
      (Associated.proj : (frameBundle F E h).Associated (RepSpace ρ) → B) :=
  Associated.trivialization
    (FrameBundle.triv (FrameBundle.modelEquiv F h) E (trivializationAt F E x))
    fun p hp g => congrArg Prod.snd (FrameBundle.pretriv_smul _ E _ p hp g)

/-- An auxiliary device, not part of the standard definition: the identification of the fibre over `b`
with `ℝᵏ` given by the chart `trivializationAt F E b` and the basis `FrameBundle.modelEquiv F h`,
used to transport `AddCommGroup`, `Module ℝ` and the topology to the fibre. It sends `[p, v]` to
`ρ(e_b(p)) v` (`Bundle.AssociatedRep.fiberEquiv_cls`). The transported addition and scalar
multiplication satisfy `[p, v] + [p, w] = [p, v + w]` and `c • [p, v] = [p, c • v]`
(`Bundle.AssociatedRep.cls_add`, `Bundle.AssociatedRep.cls_smul`).
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p. 89.
See more: Freed, Differential geometry; Miller, Lectures on Algebraic Topology, Construction 55.4 and
following paragraph.
Catalogue: qt-con-vector-bundle-associated-to-a-representation. -/
def fiberEquiv (b : B) : associatedRep F E h ρ b ≃ RepSpace ρ where
  toFun z := (localTriv F E h ρ b z.1).2
  invFun v := ⟨(localTriv F E h ρ b).toOpenPartialHomeomorph.symm (b, v),
    (localTriv F E h ρ b).proj_symm_apply' (mem_baseSet_trivializationAt F E b)⟩
  left_inv := by
    rintro ⟨z, rfl⟩
    have hz : Associated.proj z ∈ (localTriv F E h ρ (Associated.proj z)).baseSet :=
      mem_baseSet_trivializationAt F E _
    exact Subtype.ext ((congrArg _ ((localTriv F E h ρ _).mk_proj_snd' hz)).trans
      ((localTriv F E h ρ _).left_inv ((localTriv F E h ρ _).mem_source.2 hz)))
  right_inv v := congrArg Prod.snd
    ((localTriv F E h ρ b).apply_symm_apply' (mem_baseSet_trivializationAt F E b))

/-- The fibre is a real vector space: `[p, v] + [p, w] = [p, v + w]`, `c • [p, v] = [p, c • v]`.
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p. 89.
See more: Miller, Lectures on Algebraic Topology (18.905/906), Construction 55.4 and following
paragraph; Freed, Differential geometry; Michor, Topics in Differential Geometry, 18.11.
Catalogue: qt-con-vector-bundle-associated-to-a-representation. -/
instance (b : B) : AddCommGroup (associatedRep F E h ρ b) := (fiberEquiv F E h ρ b).addCommGroup

/-- The real vector space structure of the fibre.
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p. 89.
See more: Miller, Lectures on Algebraic Topology (18.905/906), Construction 55.4 and following
paragraph; Freed, Differential geometry; Michor, Topics in Differential Geometry, 18.11.
Catalogue: qt-con-vector-bundle-associated-to-a-representation. -/
instance (b : B) : Module ℝ (associatedRep F E h ρ b) := (fiberEquiv F E h ρ b).module ℝ

/-- The topology of the fibre, that of `ℝᵏ`.
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p. 89.
See more: Miller, Lectures on Algebraic Topology (18.905/906), Construction 55.4 and following
paragraph; Freed, Differential geometry; Michor, Topics in Differential Geometry, 18.11.
Catalogue: qt-con-vector-bundle-associated-to-a-representation. -/
instance (b : B) : TopologicalSpace (associatedRep F E h ρ b) :=
  TopologicalSpace.induced (fiberEquiv F E h ρ b) inferInstance

open scoped Classical in
/-- `localTriv x` as a pretrivialisation of the family of fibres `associatedRep F E h ρ`.
Off the base set its inverse sends `(b, v)` to the junk value `(fiberEquiv F E h ρ b).symm v`.
An auxiliary device feeding `vectorPrebundle` (compare the usual
associated-bundle construction); its forward values off the base set are `localTriv`'s and carry no meaning.
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p. 89.
See more: Freed, Differential geometry; Miller, Lectures on Algebraic Topology, Construction 55.4 and
following paragraph.
Catalogue: qt-con-vector-bundle-associated-to-a-representation. -/
def localPretriv (x : B) :
    Pretrivialization (RepSpace ρ) (π (RepSpace ρ) (associatedRep F E h ρ)) where
  toFun q := (q.1, (localTriv F E h ρ x q.2.1).2)
  invFun y := ⟨y.1, if hy : y.1 ∈ (localTriv F E h ρ x).baseSet then
      ⟨(localTriv F E h ρ x).toOpenPartialHomeomorph.symm y,
        (localTriv F E h ρ x).proj_symm_apply' hy⟩
    else (fiberEquiv F E h ρ y.1).symm y.2⟩
  source := π (RepSpace ρ) (associatedRep F E h ρ) ⁻¹' (localTriv F E h ρ x).baseSet
  target := (localTriv F E h ρ x).baseSet ×ˢ univ
  map_source' _ hq := ⟨hq, trivial⟩
  map_target' _ hy := hy.1
  left_inv' := by
    rintro ⟨_, z, rfl⟩ hz
    change Associated.proj z ∈ (localTriv F E h ρ x).baseSet at hz
    simp only [hz, ↓reduceDIte]
    exact congrArg (TotalSpace.mk _) (Subtype.ext ((congrArg _
      ((localTriv F E h ρ x).mk_proj_snd' hz)).trans
      ((localTriv F E h ρ x).left_inv ((localTriv F E h ρ x).mem_source.2 hz))))
  right_inv' := by
    rintro ⟨b, v⟩ ⟨hb, -⟩
    dsimp only at hb ⊢
    simp only [hb, ↓reduceDIte]
    exact congrArg (fun q : B × RepSpace ρ => (b, q.2))
      ((localTriv F E h ρ x).apply_symm_apply' hb)
  open_target := (localTriv F E h ρ x).open_baseSet.prod isOpen_univ
  baseSet := (localTriv F E h ρ x).baseSet
  open_baseSet := (localTriv F E h ρ x).open_baseSet
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

/-- The vector prebundle structure on `associatedRep F E h ρ`: the pretrivialisations
`localPretriv x` are fibrewise linear, with transition maps `b ↦ ρ(g_{xy}(b))` for the transition
maps `g_{xy}` of `E` read in `ℝⁿ`, continuous since `ρ` is. The transition maps depend on the
chosen basis `FrameBundle.modelEquiv F h`, and `ρ` is taken continuous where some treatments ask
only for a homomorphism.
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p. 89.
See more: Freed, Differential geometry; Miller, Lectures on Algebraic Topology, Construction 55.4 and
following paragraph.
Catalogue: qt-con-vector-bundle-associated-to-a-representation. -/
def vectorPrebundle : VectorPrebundle ℝ (RepSpace ρ) (associatedRep F E h ρ) :=
  let eP := fun x => FrameBundle.triv (FrameBundle.modelEquiv F h) E (trivializationAt F E x)
  let cc := fun x y b => FrameBundle.toGL n (((FrameBundle.modelEquiv F h).symm.trans
    (Trivialization.coordChangeL ℝ (trivializationAt F E y) (trivializationAt F E x)
      b).toLinearEquiv).trans (FrameBundle.modelEquiv F h))
  have hmk : ∀ (x : B) (p : TotalSpace (GL (Fin n) ℝ) (FrameBundle.Frame n E))
      (v : RepSpace ρ), p.1 ∈ (trivializationAt F E x).baseSet →
      localTriv F E h ρ x (Quot.mk _ (p, v)) = (p.1, (eP x p).2 • v) := by
    intro x p v hp
    classical
    exact if_pos hp
  have hchart : ∀ (x b : B) (f : FrameBundle.Frame n E b)
      (hx : b ∈ (trivializationAt F E x).baseSet),
      (eP x ⟨b, f⟩).2 = FrameBundle.chart (FrameBundle.modelEquiv F h) _ hx f :=
    fun x _ f hx => congrArg Prod.snd (FrameBundle.pretriv_apply _ E _ hx f)
  have key1 : ∀ (x y b : B) (f : FrameBundle.Frame n E b)
      (hx : b ∈ (trivializationAt F E x).baseSet) (hy : b ∈ (trivializationAt F E y).baseSet),
      (eP x ⟨b, f⟩).2 = cc x y b * (eP y ⟨b, f⟩).2 := by
    intro x y b f hx hy
    rw [hchart x b f hx, hchart y b f hy]
    simp only [cc, FrameBundle.chart]
    rw [← map_mul, LinearEquiv.mul_eq_trans, Trivialization.coe_coordChangeL' _ _ ⟨hy, hx⟩]
    congr 1
    ext w
    simp only [LinearEquiv.trans_apply, Trivialization.linearEquivAt_apply,
      LinearEquiv.symm_apply_apply, Trivialization.linearEquivAt_symm_apply,
      (trivializationAt F E y).symm_apply_apply_mk hy]
  have key2 : ∀ (x y b : B) (z : associatedRep F E h ρ b),
      b ∈ (trivializationAt F E x).baseSet → b ∈ (trivializationAt F E y).baseSet →
      (localTriv F E h ρ x z.1).2 = cc x y b • (localTriv F E h ρ y z.1).2 := by
    rintro x y b ⟨z, rfl⟩
    induction z using Quot.ind with
    | mk q =>
      obtain ⟨⟨b, f⟩, v⟩ := q
      intro hx hy
      exact (congrArg Prod.snd (hmk x _ v hx)).trans
        ((congrArg (· • v) (key1 x y b f hx hy)).trans ((mul_smul _ _ v).trans
          (congrArg (cc x y b • ·) (congrArg Prod.snd (hmk y _ v hy)).symm)))
  { pretrivializationAtlas := range (localPretriv F E h ρ)
    pretrivialization_linear' := by
      rintro _ ⟨x, rfl⟩
      refine ⟨fun b hb => ?_⟩
      have hlin : ∀ z : associatedRep F E h ρ b, (localPretriv F E h ρ x ⟨b, z⟩).2 =
          cc x b b • fiberEquiv F E h ρ b z :=
        fun z => key2 x b b z hb (mem_baseSet_trivializationAt F E b)
      refine ⟨fun z w => ?_, fun c z => ?_⟩
      · simp only [hlin]
        rw [← smul_add]
        exact congrArg _ ((fiberEquiv F E h ρ b).apply_symm_apply _)
      · simp only [hlin]
        rw [← smul_comm]
        exact congrArg _ ((fiberEquiv F E h ρ b).apply_symm_apply _)
    pretrivializationAt := localPretriv F E h ρ
    mem_base_pretrivializationAt x := mem_baseSet_trivializationAt F E x
    pretrivialization_mem_atlas x := ⟨x, rfl⟩
    exists_coordChange := by
      rintro _ ⟨y, rfl⟩ _ ⟨x, rfl⟩
      refine ⟨fun b => LinearMap.toContinuousLinearMap
        (DistribSMul.toLinearMap ℝ (RepSpace ρ) (cc x y b)), ?_, ?_⟩
      · exact continuousOn_clm_apply.2 fun v =>
          (FrameBundle.continuousOn_transition (FrameBundle.modelEquiv F h) E _ _).smul
            continuousOn_const
      · intro b hb v
        have hs : (localTriv F E h ρ y ((localPretriv F E h ρ y).symm b v).1).2 = v :=
          congrArg Prod.snd ((localPretriv F E h ρ y).apply_mk_symm hb.1 v)
        have := key2 x y b ((localPretriv F E h ρ y).symm b v) hb.2 hb.1
        exact (this.trans (congrArg (cc x y b • ·) hs)).symm
    totalSpaceMk_isInducing b :=
      isInducing_const_prod.2 (IsInducing.induced (fiberEquiv F E h ρ b)) }

/-- The topology on the total space of `associatedRep F E h ρ`, from its local trivialisations.
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p. 89.
See more: Miller, Lectures on Algebraic Topology (18.905/906), Construction 55.4 and following
paragraph; Freed, Differential geometry; Michor, Topics in Differential Geometry, 18.11.
Catalogue: qt-con-vector-bundle-associated-to-a-representation. -/
instance : TopologicalSpace (TotalSpace (RepSpace ρ) (associatedRep F E h ρ)) :=
  (vectorPrebundle F E h ρ).totalSpaceTopology

/-- `associatedRep F E h ρ` is a fibre bundle with fibre `ℝᵏ`.
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p. 89.
See more: Miller, Lectures on Algebraic Topology (18.905/906), Construction 55.4 and following
paragraph; Freed, Differential geometry; Michor, Topics in Differential Geometry, 18.11.
Catalogue: qt-con-vector-bundle-associated-to-a-representation. -/
instance : FiberBundle (RepSpace ρ) (associatedRep F E h ρ) :=
  (vectorPrebundle F E h ρ).toFiberBundle

/-- `associatedRep F E h ρ` is a real vector bundle of rank `k`.
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p. 89.
See more: Miller, Lectures on Algebraic Topology (18.905/906), Construction 55.4 and following
paragraph; Freed, Differential geometry; Michor, Topics in Differential Geometry, 18.11.
Catalogue: qt-con-vector-bundle-associated-to-a-representation. -/
instance : VectorBundle ℝ (RepSpace ρ) (associatedRep F E h ρ) :=
  (vectorPrebundle F E h ρ).toVectorBundle

end Bundle.AssociatedRep
