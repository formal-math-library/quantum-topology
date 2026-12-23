import Canon.Topology.ClassifyingReduction
import Canon.Topology.EilenbergMacLane
import Canon.Lemmas.Topology.PrincipalBundle
import Canon.Lemmas.Topology.OrthonormalFrameTrivial
import Canon.Lemmas.Topology.InfiniteStiefel.Classifying
import Canon.Lemmas.HomotopyGroup.Basic
import Canon.Lemmas.HomotopyGroup.Sphere
import Canon.Lemmas.FundamentalGroup.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Affine
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Instances.ZMultiples

/-!
# Tests for the classifying pair of a homomorphism to the orthogonal group

Examples: for the trivial group the point with the trivial bundle `ℝⁿ` and its standard
frame; for the integers with the restriction of a continuous homomorphism `ρ : ℝ → O(n)`, the
circle `ℝ / ℤ` with the trivial bundle, the line being the contractible principal bundle over
it and `t` going to the standard frame over its class moved by `ρ t`; in particular the
integers with the trivial homomorphism, with the homomorphism `k ↦` rotation of the plane by
the angle `k`, which is not trivial, and with the homomorphism sending the generator to the
quarter turn; for the orthogonal group with its identity, the infinite Grassmannian with its
universal bundle.
Properties: every fibre has a frame in the image and has dimension `n`; the frame of `g • p`
is that of `p` exactly when `χ g = 1`; the base is path connected and the total space is
simply connected; for a group with continuous multiplication the homomorphism is continuous;
for a discrete group the base is an Eilenberg–MacLane space of type `K(G, 1)`; the map
`(c, p) ↦ ∑ i, c i • (φ p).basis i` from `ℝⁿ × P` is onto the total space of the bundle and
identifies exactly the pairs `(c, p)` and `(χ g c, g • p)`, and it is continuous and open, so
that the total space of the bundle is the quotient space of `ℝⁿ × P` by the group.
Non-examples: the frame bundle of the line over a point, with the group `O(1)` and the
identity maps, whose total space has two path components; the circle over itself for the
trivial group, which is not simply connected, and the spheres, simply connected in dimension at
least two and not weakly contractible; a frame over the line that jumps at a point.
-/

namespace Bundle.ClassifyingReductionSanity

open Topology

section Homotopy

/-- All homotopy groups of a space with at most one point are trivial. -/
theorem subsingleton_pi_of_subsingleton (k : ℕ) {P : Type*} [TopologicalSpace P]
    [Subsingleton P] (p : P) : Subsingleton (HomotopyGroup.Pi k P p) := by
  have : Subsingleton (GenLoop (Fin k) P p) :=
    ⟨fun f g => GenLoop.ext f g (fun _ => Subsingleton.elim _ _)⟩
  exact inferInstanceAs (Subsingleton (Quotient (GenLoop.Homotopic.setoid (Fin k) p)))

/-- All homotopy groups of a real topological vector space are trivial: any two maps of a cube
that agree on the boundary are joined by the straight-line homotopy. -/
theorem subsingleton_pi_of_module (k : ℕ) {V : Type*} [AddCommGroup V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [Module ℝ V] [ContinuousSMul ℝ V] (p : V) :
    Subsingleton (HomotopyGroup.Pi k V p) := by
  refine ⟨fun a b => ?_⟩
  induction a using Quotient.inductionOn with | _ f => ?_
  induction b using Quotient.inductionOn with | _ g => ?_
  refine Quotient.sound ⟨⟨ContinuousMap.Homotopy.affine f.1 g.1, fun t x hx => ?_⟩⟩
  have hf : f.1 x = p := f.2 x hx
  have hg : g.1 x = p := g.2 x hx
  change (ContinuousMap.Homotopy.affine f.1 g.1) (t, x) = f.1 x
  rw [ContinuousMap.Homotopy.affine_apply, hf, hg]
  simp

end Homotopy

section Properties

variable {G P X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace P] [MulAction G P]
  [TopologicalSpace X] {n : ℕ} {E : X → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
  {χ : G →* Matrix.orthogonalGroup (Fin n) ℝ} {pr : P → X}
  {φ : P → (orthonormalFrameBundle n E).TotalSpace}

/-- Every point of the base has a frame in the image of `φ`. -/
theorem exists_proj_eq (h : IsClassifyingReduction χ pr φ) (x : X) :
    ∃ p : P, (φ p).proj = x := by
  obtain ⟨p, rfl⟩ := h.1.surjective x
  exact ⟨p, h.2.2.2.1 p⟩

/-- Every fibre of the bundle has dimension `n`. -/
theorem finrank_fibre (h : IsClassifyingReduction χ pr φ) (x : X) :
    Module.finrank ℝ (E x) = n := by
  obtain ⟨p, rfl⟩ := exists_proj_eq h x
  rw [Module.finrank_eq_card_basis (φ p).basis.toBasis, Fintype.card_fin]

/-- The frame of `g • p` is the frame of `p` exactly when `χ g = 1`. -/
theorem map_smul_eq_iff (h : IsClassifyingReduction χ pr φ) (g : G) (p : P) :
    φ (g • p) = φ p ↔ χ g = 1 := by
  rw [h.2.2.2.2 g p]
  constructor
  · intro hg
    refine OrthonormalFrameB.smul_left_injective (φ p) ?_
    change χ g • φ p = (1 : Matrix.orthogonalGroup (Fin n) ℝ) • φ p
    rw [hg, one_smul]
  · intro hg
    rw [hg, one_smul]

/-- The base of a classifying pair is path connected. -/
theorem pathConnectedSpace (h : IsClassifyingReduction χ pr φ) : PathConnectedSpace X := by
  obtain ⟨p⟩ := h.2.1.1
  have h0 : Subsingleton (ZerothHomotopy P) := by
    have := h.2.1.2 0 p
    exact ⟨fun a b => (HomotopyGroup.pi0EquivZerothHomotopy (X := P) (x := p)).symm.injective
      (Subsingleton.elim _ _)⟩
  have hP : PathConnectedSpace P :=
    pathConnectedSpace_iff_zerothHomotopy.mpr ⟨⟨⟦p⟧⟩, h0⟩
  exact h.1.surjective.pathConnectedSpace h.1.continuous

/-- The total space of the principal bundle of a classifying pair is simply connected. -/
theorem simplyConnectedSpace_totalSpace (h : IsClassifyingReduction χ pr φ) :
    SimplyConnectedSpace P := by
  obtain ⟨p⟩ := h.2.1.1
  have h0 : Subsingleton (ZerothHomotopy P) := by
    have := h.2.1.2 0 p
    exact ⟨fun a b => (HomotopyGroup.pi0EquivZerothHomotopy (X := P) (x := p)).symm.injective
      (Subsingleton.elim _ _)⟩
  have hP : PathConnectedSpace P :=
    pathConnectedSpace_iff_zerothHomotopy.mpr ⟨⟨⟦p⟧⟩, h0⟩
  refine simply_connected_iff_loops_nullhomotopic.2 ⟨hP, fun x γ => ?_⟩
  have h1 := h.2.1.2 1 x
  have hs : Subsingleton (FundamentalGroup P x) :=
    (HomotopyGroup.pi1EquivFundamentalGroup (X := P) (x := x)).symm.subsingleton
  exact Quotient.exact (hs.elim (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl x))))

/-- For a discrete group `G` the base of a classifying pair is an Eilenberg–MacLane space of
type `K(G, 1)`: the principal bundle is a covering with simply connected total space, so the
fundamental group of the base is `G`, and the higher homotopy groups of the base are those of
the total space. -/
theorem isEilenbergMacLaneOne [DiscreteTopology G] (h : IsClassifyingReduction χ pr φ) :
    IsEilenbergMacLaneOneB G X := by
  have hq : IsQuotientCoveringMap pr G := h.1.isQuotientCoveringMap
  have hsc : SimplyConnectedSpace P := simplyConnectedSpace_totalSpace h
  have hX : PathConnectedSpace X := h.1.surjective.pathConnectedSpace h.1.continuous
  refine ⟨hX, fun x => ?_⟩
  obtain ⟨p, rfl⟩ := h.1.surjective x
  refine ⟨⟨(MulEquiv.ofBijective (hq.fundamentalGroupToMulOpposite (⟨p, rfl⟩ : pr ⁻¹' {pr p}))
    ⟨hq.fundamentalGroupToMulOpposite_injective _,
      hq.fundamentalGroupToMulOpposite_surjective _⟩).trans (MulEquiv.inv' G).symm⟩,
    fun k hk => ?_⟩
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
  exact hq.isCoveringMap.subsingleton_homotopyGroup_base p (h.2.1.2 k p)

/-- For a topological group the homomorphism of a classifying pair is continuous: it is read
off from the frames of the points `g • p₀` of one orbit, which depend continuously on `g`. -/
theorem continuous_hom [IsTopologicalGroup G] (h : IsClassifyingReduction χ pr φ) :
    Continuous χ :=
  haveI := h.2.1.1
  h.1.continuous_hom_of_map_smul (orthonormalFrameBundle n E).isPrincipalBundle χ h.2.2.1
    h.2.2.2.2


/-- Every vector of the bundle is a combination of a frame in the image of `φ`: the map
`(c, p) ↦ ∑ i, c i • (φ p).basis i` from `ℝⁿ × P` is onto the total space. -/
theorem exists_eq_sum_smul_frame (h : IsClassifyingReduction χ pr φ)
    (v : TotalSpace (EuclideanSpace ℝ (Fin n)) E) :
    ∃ (p : P) (c : Fin n → ℝ),
      v = ⟨(φ p).proj, ∑ i, c i • (φ p).basis i⟩ := by
  obtain ⟨x, w⟩ := v
  obtain ⟨p, rfl⟩ := exists_proj_eq h x
  exact ⟨p, fun i => (φ p).basis.repr w i, congrArg (TotalSpace.mk _) ((φ p).basis.sum_repr w).symm⟩

/-- Two pairs `(c, p)` and `(d, q)` give the same vector of the bundle exactly when
`q = g • p` and `d = χ g c` for some `g`: the bundle is the quotient of `ℝⁿ × P` by the
diagonal action of the group. -/
theorem sum_smul_frame_eq_iff (h : IsClassifyingReduction χ pr φ) (p q : P)
    (c d : Fin n → ℝ) :
    (⟨(φ p).proj, ∑ i, c i • (φ p).basis i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) =
        ⟨(φ q).proj, ∑ i, d i • (φ q).basis i⟩ ↔
      ∃ g : G, q = g • p ∧ d = (χ g : Matrix (Fin n) (Fin n) ℝ).mulVec c := by
  have key : ∀ (g : G) (d : Fin n → ℝ),
      (⟨(φ (g • p)).proj, ∑ i, d i • (φ (g • p)).basis i⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin n)) E) =
      ⟨(φ p).proj, ∑ i, d i • rotateBasis (χ g) (φ p).basis i⟩ := by
    intro g d
    rw [h.2.2.2.2 g p]
    rfl
  constructor
  · intro heq
    have hpr : pr p = pr q := by
      rw [← h.2.2.2.1 p, ← h.2.2.2.1 q]
      exact congrArg (TotalSpace.proj (F := EuclideanSpace ℝ (Fin n)) (E := E)) heq
    obtain ⟨g, rfl⟩ := h.1.exists_smul_eq hpr
    refine ⟨g, rfl, ?_⟩
    rw [key g d] at heq
    have hv : ∑ i, c i • (φ p).basis i = ∑ i, d i • rotateBasis (χ g) (φ p).basis i :=
      eq_of_heq (TotalSpace.mk.inj heq).2
    rw [← sum_mulVec_smul_rotateBasis (χ g) (φ p).basis c] at hv
    exact (eq_of_sum_smul_eq _ hv).symm
  · rintro ⟨g, rfl, rfl⟩
    rw [key g, sum_mulVec_smul_rotateBasis]

/-- The map `(c, p) ↦ ∑ i, c i • (φ p).basis i` from `ℝⁿ × P` to the total space of the bundle
is a continuous open surjection: the total space is the quotient space of `ℝⁿ × P` by the
relation of having the same image, which by `sum_smul_frame_eq_iff` is that of lying in one
orbit of the group. -/
theorem isOpenQuotientMap_sum_smul_frame (h : IsClassifyingReduction χ pr φ) :
    IsOpenQuotientMap (fun a : (Fin n → ℝ) × P =>
      (⟨(φ a.2).proj, ∑ i, a.1 i • (φ a.2).basis i⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin n)) E)) := by
  have hφ : Continuous (fun p : P => (φ p : OrthonormalFrameB n E)) := h.2.2.1
  have hproj : ∀ p : P, (φ p).proj = pr p := h.2.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, w⟩
    obtain ⟨p, rfl⟩ := h.1.surjective x
    have hp := hproj p
    refine ⟨(fun i => inner ℝ (cast (congrArg E hp) ((φ p).basis i)) w, p), ?_⟩
    exact OrthonormalFrameB.mk_sum_inner_smul_basis (φ p) ⟨pr p, w⟩ hp
  · exact continuous_totalSpace_sum_smul (F := EuclideanSpace ℝ (Fin n)) (E := E)
      (Finset.univ : Finset (Fin n)) (f := fun a : (Fin n → ℝ) × P => (φ a.2).proj)
      (OrthonormalFrameB.continuous_proj.comp (hφ.comp continuous_snd))
      (c := fun i a => a.1 i) (v := fun i a => (φ a.2).basis i)
      (fun i _ => (continuous_apply i).comp continuous_fst)
      (fun i _ => (OrthonormalFrameB.continuous_basis_apply i).comp (hφ.comp continuous_snd))
  · refine IsOpenMap.of_nhds_le ?_
    rintro ⟨c₀, p₀⟩
    obtain ⟨e, hx, he⟩ := h.1 (pr p₀)
    have hp₀ : p₀ ∈ e.source := e.mem_source.mpr hx
    let s : X → P := fun x => e.toOpenPartialHomeomorph.symm (x, (e p₀).2)
    have hs_mem : ∀ x ∈ e.baseSet, (x, (e p₀).2) ∈ e.target := fun x hx' =>
      e.mem_target.mpr hx'
    have hs_pr : ∀ x ∈ e.baseSet, pr (s x) = x := fun x hx' =>
      e.proj_symm_apply (hs_mem x hx')
    have hs₀ : s (pr p₀) = p₀ := by
      have h1 : (pr p₀, (e p₀).2) = e p₀ := by
        rw [← e.coe_fst hp₀]
      change e.toOpenPartialHomeomorph.symm (pr p₀, (e p₀).2) = p₀
      rw [h1]
      exact e.toOpenPartialHomeomorph.left_inv hp₀
    have hs_cont : ContinuousOn s e.baseSet :=
      e.toOpenPartialHomeomorph.continuousOn_symm.comp
        (continuous_id.prodMk continuous_const).continuousOn (fun x hx' => hs_mem x hx')
    let V := {v : TotalSpace (EuclideanSpace ℝ (Fin n)) E // v.proj ∈ e.baseSet}
    have hVopen : IsOpen {v : TotalSpace (EuclideanSpace ℝ (Fin n)) E | v.proj ∈ e.baseSet} :=
      e.open_baseSet.preimage (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin n)) E)
    have hfv : ∀ m : V, (φ (s m.1.proj)).proj = m.1.proj := fun m =>
      (hproj _).trans (hs_pr _ m.2)
    let σ : V → (Fin n → ℝ) × P := fun m =>
      (fun i => inner ℝ (cast (congrArg E (hfv m)) ((φ (s m.1.proj)).basis i)) m.1.2, s m.1.proj)
    have hsV : Continuous (fun m : V => s m.1.proj) :=
      hs_cont.comp_continuous ((FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin n)) E).comp
        continuous_subtype_val) (fun m => m.2)
    have hσ : Continuous σ := by
      refine Continuous.prodMk (continuous_pi fun i => ?_) hsV
      exact OrthonormalFrameB.continuous_inner_basis (f := fun m : V => φ (s m.1.proj))
        (v := fun m : V => m.1) (hφ.comp hsV) continuous_subtype_val hfv i
    have hqσ : ∀ m : V, (⟨(φ (σ m).2).proj, ∑ i, (σ m).1 i • (φ (σ m).2).basis i⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin n)) E) = m.1 := fun m =>
      OrthonormalFrameB.mk_sum_inner_smul_basis (φ (s m.1.proj)) m.1 (hfv m)
    have key : ∀ a : (Fin n → ℝ) × P, a.2 = p₀ →
        (⟨(φ a.2).proj, ∑ i, a.1 i • (φ a.2).basis i⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin n)) E) =
          ⟨(φ p₀).proj, ∑ i, c₀ i • (φ p₀).basis i⟩ → a = (c₀, p₀) := by
      rintro ⟨c, p⟩ rfl hq
      exact Prod.ext (eq_of_sum_smul_eq _ (eq_of_heq (TotalSpace.mk.inj hq).2)) rfl
    let m₀ : V := ⟨⟨(φ p₀).proj, ∑ i, c₀ i • (φ p₀).basis i⟩, by
      change (φ p₀).proj ∈ e.baseSet
      rw [hproj p₀]
      exact hx⟩
    have hσm₀ : σ m₀ = (c₀, p₀) := by
      refine key (σ m₀) ?_ (hqσ m₀)
      change s (φ p₀).proj = p₀
      rw [hproj p₀, hs₀]
    have hval : (Subtype.val : V → TotalSpace (EuclideanSpace ℝ (Fin n)) E) =
        (fun a : (Fin n → ℝ) × P => (⟨(φ a.2).proj, ∑ i, a.1 i • (φ a.2).basis i⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin n)) E)) ∘ σ :=
      funext fun m => (hqσ m).symm
    have hnhds : Filter.map (Subtype.val : V → TotalSpace (EuclideanSpace ℝ (Fin n)) E)
        (𝓝 m₀) = 𝓝 m₀.1 :=
      map_nhds_subtype_coe_eq_nhds
        (p := fun v : TotalSpace (EuclideanSpace ℝ (Fin n)) E => v.proj ∈ e.baseSet) m₀.2
        (hVopen.mem_nhds m₀.2)
    change 𝓝 m₀.1 ≤ _
    rw [← hnhds, hval, ← Filter.map_map, ← hσm₀]
    exact Filter.map_mono hσ.continuousAt

end Properties

section Examples

/-- For the trivial group, the point with the trivial bundle with fibre `ℝⁿ` and its standard
frame is a classifying pair. -/
theorem point (n : ℕ) :
    IsClassifyingReduction (1 : PUnit →* Matrix.orthogonalGroup (Fin n) ℝ)
      (fun _ : PUnit => PUnit.unit)
      (fun _ : PUnit => (OrthonormalFrameB.mk PUnit.unit (EuclideanSpace.basisFun (Fin n) ℝ) :
        (orthonormalFrameBundle n
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))).TotalSpace)) := by
  refine ⟨?_, ⟨⟨PUnit.unit⟩, fun k p => subsingleton_pi_of_subsingleton k p⟩, continuous_const,
    fun _ => rfl, fun g p => ?_⟩
  · exact IsPrincipalBundle.of_homeomorph (Homeomorph.punitProd PUnit).symm
      (fun _ _ => Subsingleton.elim _ _)
  · rw [MonoidHom.one_apply]
    exact (one_smul _ _).symm

/-- For the group of the translations of the line by the integers, with the trivial
homomorphism to `O(n)`, the circle `ℝ / ℤ` with the trivial bundle with fibre `ℝⁿ` is a
classifying pair: the line is a contractible principal bundle over the circle, and a point
of the line goes to the standard frame over its class. -/
theorem circle (n : ℕ) :
    IsClassifyingReduction
      (1 : Multiplicative (AddSubgroup.zmultiples (1 : ℝ)) →* Matrix.orthogonalGroup (Fin n) ℝ)
      ((↑) : ℝ → UnitAddCircle)
      (fun t : ℝ => (OrthonormalFrameB.mk (t : UnitAddCircle) (EuclideanSpace.basisFun (Fin n) ℝ) :
        (orthonormalFrameBundle n
          (Bundle.Trivial UnitAddCircle (EuclideanSpace ℝ (Fin n)))).TotalSpace)) := by
  have hpr : IsPrincipalBundle (Multiplicative (AddSubgroup.zmultiples (1 : ℝ)))
      ((↑) : ℝ → UnitAddCircle) :=
    ((AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).toMultiplicative _).isPrincipalBundle
  refine ⟨hpr, ⟨⟨0⟩, fun k p => subsingleton_pi_of_module k p⟩, ?_, fun _ => rfl, fun g t => ?_⟩
  · refine OrthonormalFrameB.isInducing_toProd.continuous_iff.mpr ?_
    exact hpr.continuous.prodMk (continuous_pi fun i =>
      OrthonormalFrameB.continuous_trivial_mk UnitAddCircle hpr.continuous _)
  · rw [MonoidHom.one_apply]
    refine Eq.trans ?_ (one_smul _ _).symm
    exact congrArg (fun x : UnitAddCircle => (OrthonormalFrameB.mk x
      (EuclideanSpace.basisFun (Fin n) ℝ) : OrthonormalFrameB n
        (Bundle.Trivial UnitAddCircle (EuclideanSpace ℝ (Fin n))))) (hpr.map_smul g t)

/-- For the group of the translations of the line by the integers and the restriction `χ` to
it of a continuous homomorphism `ρ` from the reals to `O(n)`, the circle `ℝ / ℤ` with the
trivial bundle with fibre `ℝⁿ` is a classifying pair: the line is a contractible principal
bundle over the circle, and the point `t` of the line goes to the standard frame over its
class moved by `ρ t`. For `ρ = 1` the homomorphism `χ` is trivial. -/
theorem circle_hom (n : ℕ) (ρ : Multiplicative ℝ →* Matrix.orthogonalGroup (Fin n) ℝ)
    (hρ : Continuous ρ) :
    IsClassifyingReduction
      (ρ.comp (AddMonoidHom.toMultiplicative (AddSubgroup.zmultiples (1 : ℝ)).subtype))
      ((↑) : ℝ → UnitAddCircle)
      (fun t : ℝ => ρ (Multiplicative.ofAdd t) •
        (OrthonormalFrameB.mk (t : UnitAddCircle) (EuclideanSpace.basisFun (Fin n) ℝ) :
          (orthonormalFrameBundle n
            (Bundle.Trivial UnitAddCircle (EuclideanSpace ℝ (Fin n)))).TotalSpace)) := by
  have hpr : IsPrincipalBundle (Multiplicative (AddSubgroup.zmultiples (1 : ℝ)))
      ((↑) : ℝ → UnitAddCircle) :=
    ((AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).toMultiplicative _).isPrincipalBundle
  refine ⟨hpr, ⟨⟨0⟩, fun k p => subsingleton_pi_of_module k p⟩, ?_, fun _ => rfl, fun g t => ?_⟩
  · exact (OrthonormalFrameB.trivialHomeomorph UnitAddCircle n).symm.continuous.comp
      (hpr.continuous.prodMk (hρ.comp continuous_ofAdd))
  · have hg : ((g • t : ℝ) : UnitAddCircle) = t := hpr.map_smul g t
    have hmul : Multiplicative.ofAdd (g • t) =
        AddMonoidHom.toMultiplicative (AddSubgroup.zmultiples (1 : ℝ)).subtype g *
          Multiplicative.ofAdd t := rfl
    change (ρ (Multiplicative.ofAdd (g • t)) •
        OrthonormalFrameB.mk ((g • t : ℝ) : UnitAddCircle) (EuclideanSpace.basisFun (Fin n) ℝ) :
          OrthonormalFrameB n (Bundle.Trivial UnitAddCircle (EuclideanSpace ℝ (Fin n)))) =
      ρ (AddMonoidHom.toMultiplicative (AddSubgroup.zmultiples (1 : ℝ)).subtype g) •
        ρ (Multiplicative.ofAdd t) •
          OrthonormalFrameB.mk (t : UnitAddCircle) (EuclideanSpace.basisFun (Fin n) ℝ)
    rw [← mul_smul, ← map_mul, ← hmul, hg]

/-- The rotation of the plane by the angle `t`, as a homomorphism from the additive group of
the reals to the orthogonal group. -/
noncomputable def rotation : Multiplicative ℝ →* Matrix.orthogonalGroup (Fin 2) ℝ where
  toFun t := ⟨!![Real.cos t.toAdd, -Real.sin t.toAdd; Real.sin t.toAdd, Real.cos t.toAdd], by
    rw [Matrix.mem_orthogonalGroup_iff]
    have h := Real.sin_sq_add_cos_sq t.toAdd
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith⟩
  map_one' := by
    refine Subtype.ext ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' s t := by
    refine Subtype.ext ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Real.cos_add, Real.sin_add] <;> ring

/-- The rotation depends continuously on the angle. -/
theorem continuous_rotation : Continuous rotation := by
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

/-- The homomorphism from the translations of the line by the integers to the orthogonal
group of the plane that sends the translation by `k` to the rotation by the angle `k`. -/
noncomputable def rotationInt :
    Multiplicative (AddSubgroup.zmultiples (1 : ℝ)) →* Matrix.orthogonalGroup (Fin 2) ℝ :=
  rotation.comp (AddMonoidHom.toMultiplicative (AddSubgroup.zmultiples (1 : ℝ)).subtype)

/-- The homomorphism `rotationInt` is not trivial: the translation by `1` goes to the rotation
by the angle `1`, which is not the identity. -/
theorem rotationInt_ne_one : rotationInt ≠ 1 := by
  intro h
  have h1 := congrArg (fun f : Multiplicative (AddSubgroup.zmultiples (1 : ℝ)) →*
    Matrix.orthogonalGroup (Fin 2) ℝ =>
      ((f (Multiplicative.ofAdd ⟨1, AddSubgroup.mem_zmultiples 1⟩) :
        Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0) h
  have h2 : Real.cos 1 = 1 := by simpa [rotationInt, rotation] using h1
  have h3 := (Real.cos_eq_one_iff_of_lt_of_lt (x := 1) (by linarith [Real.pi_pos])
    (by linarith [Real.two_le_pi])).mp h2
  exact one_ne_zero h3

/-- The standard frame of the trivial plane bundle over the circle `ℝ / ℤ`, over the class of
a point of the line. -/
noncomputable def standardFrame (t : ℝ) : (orthonormalFrameBundle 2
    (Bundle.Trivial UnitAddCircle (EuclideanSpace ℝ (Fin 2)))).TotalSpace :=
  OrthonormalFrameB.mk (t : UnitAddCircle) (EuclideanSpace.basisFun (Fin 2) ℝ)

/-- A classifying pair with a homomorphism that is not trivial. For the group of the
translations of the line by the integers and the homomorphism that sends the translation by
`k` to the rotation of the plane by the angle `k`, the circle `ℝ / ℤ` with the trivial plane
bundle is a classifying pair: a point `t` of the line goes to the standard frame over its
class rotated by the angle `t`; and this homomorphism is not the trivial one. -/
theorem circle_rotation :
    IsClassifyingReduction rotationInt ((↑) : ℝ → UnitAddCircle)
        (fun t : ℝ => rotation (Multiplicative.ofAdd t) • standardFrame t) ∧
      rotationInt ≠ 1 :=
  ⟨circle_hom 2 rotation continuous_rotation, rotationInt_ne_one⟩

/-- There is a homomorphism `ρ` from the reals to `O(2)` whose value at `1` is the quarter
turn, such that for the integers with the restriction of `ρ`, which sends the generator to the
quarter turn, the circle with the trivial plane bundle is a classifying pair, the point `t` of
the line going to the standard frame over its class moved by `ρ t`: the rotation by the angle
`t π / 2`. -/
theorem circle_quarterTurn :
    ∃ ρ : Multiplicative ℝ →* Matrix.orthogonalGroup (Fin 2) ℝ,
      (ρ (Multiplicative.ofAdd 1) : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; 1, 0] ∧
      IsClassifyingReduction
        (ρ.comp (AddMonoidHom.toMultiplicative (AddSubgroup.zmultiples (1 : ℝ)).subtype))
        ((↑) : ℝ → UnitAddCircle)
        (fun t : ℝ => ρ (Multiplicative.ofAdd t) •
          (OrthonormalFrameB.mk (t : UnitAddCircle) (EuclideanSpace.basisFun (Fin 2) ℝ) :
            (orthonormalFrameBundle 2
              (Bundle.Trivial UnitAddCircle (EuclideanSpace ℝ (Fin 2)))).TotalSpace)) := by
  have hρ : Continuous (rotation.comp
      (AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft (Real.pi / 2)))) :=
    continuous_rotation.comp (continuous_ofAdd.comp
      ((continuous_const.mul continuous_id).comp continuous_toAdd))
  refine ⟨_, ?_, circle_hom 2 _ hρ⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotation]

open scoped RealInfinity BO.universalBundle in
/-- For the orthogonal group with its identity, the infinite Grassmannian with its universal bundle
is a classifying pair: the principal bundle is the infinite Stiefel manifold of the orthonormal
tuples of `n` vectors of `ℝ^∞`, and such a tuple goes to itself, as a basis of the plane that it
spans. -/
theorem grassmannian (n : ℕ) :
    IsClassifyingReduction (E := BO.universalBundle n)
      (MonoidHom.id (Matrix.orthogonalGroup (Fin n) ℝ))
      (RealInfinity.OrthonormalFrames.plane (n := n)) RealInfinity.OrthonormalFrames.frame :=
  RealInfinity.OrthonormalFrames.isClassifyingReduction_frame n

end Examples

section NonExamples

/-- The frame bundle of the line over a point, with the group `O(1)` and the identity maps, is
not a classifying pair: it is a principal bundle with an equivariant map to the frames, but
its total space, two points, is not path connected. -/
theorem not_frameBundle_line :
    ¬ IsClassifyingReduction (MonoidHom.id (Matrix.orthogonalGroup (Fin 1) ℝ))
      (orthonormalFrameBundle 1 (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))).proj
      id := by
  intro h
  let Q := OrthonormalFrameB 1 (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
  let p₀ : Q := OrthonormalFrameB.mk PUnit.unit (EuclideanSpace.basisFun (Fin 1) ℝ)
  let p₁ : Q := (-1 : Matrix.orthogonalGroup (Fin 1) ℝ) • p₀
  have hX : Subsingleton (HomotopyGroup.Pi 0 Q p₀) := h.2.1.2 0 p₀
  have h3 : (⟦p₀⟧ : ZerothHomotopy Q) = ⟦p₁⟧ :=
    (HomotopyGroup.pi0EquivZerothHomotopy (X := Q) (x := p₀)).symm.injective
      (Subsingleton.elim _ _)
  obtain ⟨γ⟩ : Joined p₀ p₁ := Quotient.exact h3
  let f : Q → ℝ := fun p =>
    ((OrthonormalFrameB.trivialHomeomorph PUnit 1 p).2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
  have hf : Continuous f := by
    have hval : Continuous (fun g : Matrix.orthogonalGroup (Fin 1) ℝ =>
        (g : Matrix (Fin 1) (Fin 1) ℝ)) := continuous_subtype_val
    exact (continuous_apply 0).comp ((continuous_apply 0).comp (hval.comp
      (continuous_snd.comp (OrthonormalFrameB.trivialHomeomorph PUnit 1).continuous)))
  have hf0 : f p₀ = 1 := by
    change inner ℝ (EuclideanSpace.basisFun (Fin 1) ℝ 0) (EuclideanSpace.basisFun (Fin 1) ℝ 0) = 1
    rw [real_inner_self_eq_norm_sq, (EuclideanSpace.basisFun (Fin 1) ℝ).orthonormal.1 0]
    norm_num
  have hf1 : f p₁ = -1 := by
    change ((OrthonormalFrameB.trivialHomeomorph PUnit 1
      ((-1 : Matrix.orthogonalGroup (Fin 1) ℝ) • p₀)).2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = -1
    rw [OrthonormalFrameB.trivialHomeomorph_smul]
    change (-(1 : Matrix (Fin 1) (Fin 1) ℝ) *
      ((OrthonormalFrameB.trivialHomeomorph PUnit 1 p₀).2 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0
        = -1
    rw [neg_one_mul, Matrix.neg_apply]
    exact congrArg Neg.neg hf0
  have hne : ∀ p : Q, f p ≠ 0 := by
    intro p hp
    have hmem := (OrthonormalFrameB.trivialHomeomorph PUnit 1 p).2.2
    rw [Matrix.mem_orthogonalGroup_iff] at hmem
    have h00 := congrFun (congrFun hmem 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one, Matrix.one_apply_eq]
      at h00
    change f p * f p = 1 at h00
    rw [hp, zero_mul] at h00
    exact zero_ne_one h00
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge (hf.comp γ.continuous) (c := 0)
    ⟨1, by simp [hf1]⟩ ⟨0, by simp [hf0]⟩
  exact hne _ ht

/-- The circle with the trivial bundle and its standard frame is not a classifying pair for
the trivial group: the circle is path connected but not simply connected. -/
theorem not_circle_unit (n : ℕ) :
    ¬ IsClassifyingReduction (1 : PUnit →* Matrix.orthogonalGroup (Fin n) ℝ)
      (id : UnitAddCircle → UnitAddCircle)
      (fun x : UnitAddCircle => (OrthonormalFrameB.mk x (EuclideanSpace.basisFun (Fin n) ℝ) :
        (orthonormalFrameBundle n
          (Bundle.Trivial UnitAddCircle (EuclideanSpace ℝ (Fin n)))).TotalSpace)) := by
  intro h
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  exact AddCircle.not_simplyConnectedSpace 1 (simplyConnectedSpace_totalSpace h)

/-- The sphere of dimension `m ≥ 1` with the trivial bundle and its standard frame is not a
classifying pair for the trivial group: its `m`-th homotopy group is not trivial. For `m ≥ 2` it is
simply connected, which is not enough. -/
theorem not_sphere_unit (n : ℕ) {m : ℕ} (hm : 0 < m) :
    ¬ IsClassifyingReduction (1 : PUnit →* Matrix.orthogonalGroup (Fin n) ℝ)
      (id : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → _)
      (fun x => (OrthonormalFrameB.mk x (EuclideanSpace.basisFun (Fin n) ℝ) :
        (orthonormalFrameBundle n (Bundle.Trivial _ (EuclideanSpace ℝ (Fin n)))).TotalSpace)) :=
  fun h => EuclideanSpace.not_subsingleton_homotopyGroup_sphere hm (h.2.1.2 m _)

/-- A frame of the trivial line bundle over the line that jumps at `0` (the standard frame
over `t ≤ 0`, its negative over `t > 0`) does not make the line a classifying pair for the
trivial group, although the line is contractible and the frame lies over the identity: the
map to the frames has to be continuous. -/
theorem not_jumping_frame :
    ¬ IsClassifyingReduction (1 : PUnit →* Matrix.orthogonalGroup (Fin 1) ℝ) (id : ℝ → ℝ)
      (fun t : ℝ => ((OrthonormalFrameB.trivialHomeomorph ℝ 1).symm (t, if t ≤ 0 then 1 else -1) :
        (orthonormalFrameBundle 1 (Bundle.Trivial ℝ (EuclideanSpace ℝ (Fin 1)))).TotalSpace)) := by
  intro h
  have hc : Continuous (fun t : ℝ => (OrthonormalFrameB.trivialHomeomorph ℝ 1).symm
      (t, if t ≤ 0 then (1 : Matrix.orthogonalGroup (Fin 1) ℝ) else -1)) := h.2.2.1
  have hval : Continuous (fun g : Matrix.orthogonalGroup (Fin 1) ℝ =>
      (g : Matrix (Fin 1) (Fin 1) ℝ)) := continuous_subtype_val
  have h2 : Continuous (fun t : ℝ =>
      (((OrthonormalFrameB.trivialHomeomorph ℝ 1) ((OrthonormalFrameB.trivialHomeomorph ℝ 1).symm
        (t, if t ≤ 0 then (1 : Matrix.orthogonalGroup (Fin 1) ℝ) else -1))).2 :
          Matrix (Fin 1) (Fin 1) ℝ) 0 0) :=
    (continuous_apply 0).comp ((continuous_apply 0).comp (hval.comp (continuous_snd.comp
      ((OrthonormalFrameB.trivialHomeomorph ℝ 1).continuous.comp hc))))
  simp only [Homeomorph.apply_symm_apply] at h2
  have key : ∀ t : ℝ, ((if t ≤ 0 then (1 : Matrix.orthogonalGroup (Fin 1) ℝ) else -1 :
      Matrix.orthogonalGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ) 0 0 =
        if t ≤ 0 then (1 : ℝ) else -1 := by
    intro t
    split_ifs
    · change (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 1
      simp
    · change (-(1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 = -1
      simp
  have h3 : Continuous (fun t : ℝ => if t ≤ 0 then (1 : ℝ) else -1) := h2.congr key
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge h3 (c := 0)
    ⟨1, by norm_num⟩ ⟨0, by norm_num⟩
  by_cases h0 : t ≤ 0
  · simp [h0] at ht
  · simp [h0] at ht

end NonExamples

end Bundle.ClassifyingReductionSanity
