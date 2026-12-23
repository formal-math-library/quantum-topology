import Canon.Lemmas.HigherCat.Equivariant
import Canon.Lemmas.Topology.HomotopyFixedMaps
import Canon.Lemmas.Topology.MapsFromContractible
import Canon.Lemmas.Topology.MilnorJoinCircle
import Canon.Topology.HomotopyFixedPoint
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Separation.Connected

/-!
# Tests for the homotopy fixed point space

The fixed points are the constant maps among the homotopy fixed points, and they are all of
them when the space is totally disconnected; for the trivial group the homotopy fixed point
space is homotopy equivalent to the space itself; the universal space has no fixed point and has
a homotopy fixed point; a group has a homotopy fixed point for its action on itself by
translations only if it is contractible; the rotations of the complex plane have a
contractible space of homotopy fixed points, not all of them constant. For a trivial action the
homotopy fixed points are the maps out of the classifying space `BG = EG / G`, and for a compact
group their space is the space of these maps. An equivariant homotopy equivalence induces a
homotopy equivalence of homotopy fixed point spaces, and a space that contracts equivariantly to
a fixed point has a contractible homotopy fixed point space.
-/

namespace MulAction.homotopyFixedPoints

open Function Set Topology unitInterval

universe u v

section General

variable {G : Type u} {X : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- The topology of the homotopy fixed point space is that of a subspace of the space of all
maps from the universal space, with the compact-open topology. -/
theorem isEmbedding_val :
    IsEmbedding fun f : homotopyFixedPoints G X => (f.1 : C(MilnorJoin G, X)) :=
  IsEmbedding.subtypeVal

/-- A constant map is a homotopy fixed point exactly when its value is a fixed point. -/
theorem exists_eq_const_iff (x : X) :
    (∃ f : homotopyFixedPoints G X, f.1 = ContinuousMap.const (MilnorJoin G) x) ↔
      x ∈ fixedPoints G X := by
  constructor
  · rintro ⟨f, hf⟩ g
    have h := f.2 g (MilnorJoin.vertex 1)
    rw [hf] at h
    exact h.symm
  · exact fun h => ⟨⟨ContinuousMap.const _ x, fun g _ => (h g).symm⟩, rfl⟩

/-- The canonical map from the fixed points to the homotopy fixed points, a fixed point going to
the constant map at it: restriction along the map from the universal space to a point. -/
def ofFixedPoints (x : fixedPoints G X) : homotopyFixedPoints G X :=
  ⟨ContinuousMap.const (MilnorJoin G) x, fun g _ => (x.2 g).symm⟩

/-- The canonical map from the fixed points to the homotopy fixed points is an embedding. -/
theorem isEmbedding_ofFixedPoints :
    IsEmbedding (ofFixedPoints : fixedPoints G X → homotopyFixedPoints G X) := by
  have hc : Continuous (ofFixedPoints : fixedPoints G X → homotopyFixedPoints G X) :=
    (ContinuousMap.continuous_const'.comp continuous_subtype_val).subtype_mk _
  have he : Continuous fun f : homotopyFixedPoints G X =>
      (f.1 : C(MilnorJoin G, X)) (MilnorJoin.vertex 1) :=
    (continuous_eval_const (MilnorJoin.vertex (1 : G))).comp isEmbedding_val.continuous
  exact IsEmbedding.of_comp hc he IsEmbedding.subtypeVal

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The group translates the vertices of its infinite join. -/
theorem smul_vertex_one (g : G) : g • MilnorJoin.vertex (1 : G) = MilnorJoin.vertex g := by
  ext i
  · rfl
  · rcases eq_or_ne i 0 with rfl | hi
    · rw [MilnorJoin.smul_coord_of_ne (by simp [MilnorJoin.vertex])]
      simp [MilnorJoin.vertex]
    · rw [MilnorJoin.smul_coord, if_pos (by simp [MilnorJoin.vertex, hi])]
      simp [MilnorJoin.vertex, hi]

/-- On the vertices of the infinite join, which form a copy of the group, a homotopy fixed point
is the orbit map of its value at the vertex of the unit. -/
theorem apply_vertex (f : homotopyFixedPoints G X) (g : G) :
    f.1 (MilnorJoin.vertex g) = g • f.1 (MilnorJoin.vertex 1) := by
  rw [← smul_vertex_one, f.2]

/-- The homotopy fixed points of a Hausdorff space are closed in the space of all maps. -/
theorem isClosed_range_val [T2Space X] :
    IsClosed (range fun f : homotopyFixedPoints G X => (f.1 : C(MilnorJoin G, X))) := by
  have h : (range fun f : homotopyFixedPoints G X => (f.1 : C(MilnorJoin G, X))) =
      ⋂ (g : G) (e : MilnorJoin G), {f : C(MilnorJoin G, X) | f (g • e) = g • f e} := by
    ext f
    simp only [mem_range, mem_iInter, mem_ofPred_eq]
    exact ⟨fun ⟨f', hf'⟩ g e => hf' ▸ f'.2 g e, fun hf => ⟨⟨f, hf⟩, rfl⟩⟩
  rw [h]
  exact isClosed_iInter fun g => isClosed_iInter fun e =>
    isClosed_eq (continuous_eval_const _) ((continuous_const_smul g).comp (continuous_eval_const _))

/-- An equivariant map of spaces induces a map of homotopy fixed point spaces, by
composition. -/
theorem exists_map {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    (φ : C(X, Y)) (hφ : ∀ (g : G) (x : X), φ (g • x) = g • φ x) :
    ∃ F : C(homotopyFixedPoints G X, homotopyFixedPoints G Y), ∀ f, (F f).1 = φ.comp f.1 :=
  ⟨⟨fun f => ⟨φ.comp f.1, fun g e => by
      rw [ContinuousMap.comp_apply, f.2 g e, hφ, ContinuousMap.comp_apply]⟩,
    ((ContinuousMap.continuous_postcomp φ).comp isEmbedding_val.continuous).subtype_mk _⟩,
    fun _ => rfl⟩

/-- The identity of the universal space is a homotopy fixed point of the universal space. -/
theorem exists_eq_id : ∃ f : homotopyFixedPoints G (MilnorJoin G),
    f.1 = ContinuousMap.id (MilnorJoin G) :=
  ⟨⟨ContinuousMap.id _, fun _ _ => rfl⟩, rfl⟩

/-- The equivariant self-maps of the universal space act on the homotopy fixed points of every
space by composition. -/
theorem exists_eq_comp (ψ : homotopyFixedPoints G (MilnorJoin G)) (f : homotopyFixedPoints G X) :
    ∃ h : homotopyFixedPoints G X, h.1 = f.1.comp ψ.1 :=
  ⟨⟨f.1.comp ψ.1, fun g e => by
    rw [ContinuousMap.comp_apply, ψ.2 g e, f.2, ContinuousMap.comp_apply]⟩, rfl⟩

omit [IsTopologicalGroup G] in
/-- A group with more than one element has no fixed point on its universal space. -/
theorem fixedPoints_milnorJoin [Nontrivial G] : fixedPoints G (MilnorJoin G) = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact hg (MilnorJoin.eq_one_of_smul_eq (hx g))

/-- The canonical map from the fixed points to the homotopy fixed points need not be an
equivalence: for the universal space of a group with more than one element there is no fixed
point, and the identity is a homotopy fixed point. -/
theorem isEmpty_fixedPoints_and_nonempty_milnorJoin [Nontrivial G] :
    IsEmpty (fixedPoints G (MilnorJoin G)) ∧ Nonempty (homotopyFixedPoints G (MilnorJoin G)) :=
  ⟨by rw [fixedPoints_milnorJoin]; exact isEmpty_coe_sort.2 rfl, ⟨⟨ContinuousMap.id _,
    fun _ _ => rfl⟩⟩⟩

/-- Every homotopy fixed point of a totally disconnected space, such as a discrete one, is the
constant map at a fixed point, the universal space being connected. -/
theorem surjective_ofFixedPoints [TotallyDisconnectedSpace X] :
    Surjective (ofFixedPoints : fixedPoints G X → homotopyFixedPoints G X) := by
  rintro ⟨f, hf⟩
  have hc : ∀ e : MilnorJoin G, f e = f (MilnorJoin.vertex 1) := fun e =>
    (isPreconnected_range f.continuous).subsingleton (mem_range_self e) (mem_range_self _)
  have hfix : f (MilnorJoin.vertex 1) ∈ fixedPoints G X := fun g => by
    rw [← hf g, hc]
  exact ⟨⟨_, hfix⟩, Subtype.ext (ContinuousMap.ext fun e => (hc e).symm)⟩

/-- For a totally disconnected space the homotopy fixed point space is the space of fixed
points. -/
theorem nonempty_homeomorph_fixedPoints [TotallyDisconnectedSpace X] :
    Nonempty (fixedPoints G X ≃ₜ homotopyFixedPoints G X) :=
  ⟨(Equiv.ofBijective _ ⟨isEmbedding_ofFixedPoints.injective,
    surjective_ofFixedPoints⟩).toHomeomorphOfIsInducing isEmbedding_ofFixedPoints.isInducing⟩

/-- For the trivial group every map out of the universal space is a homotopy fixed point. -/
theorem surjective_val [Subsingleton G] :
    Surjective fun f : homotopyFixedPoints G X => (f.1 : C(MilnorJoin G, X)) :=
  fun f => ⟨⟨f, fun g e => by rw [Subsingleton.elim g 1, one_smul, one_smul]⟩, rfl⟩

/-- For the trivial group the inclusion of the space as the constant maps is a homotopy
equivalence onto its homotopy fixed point space. -/
theorem exists_homotopyEquiv [Subsingleton G] :
    ∃ h : ContinuousMap.HomotopyEquiv X (homotopyFixedPoints G X),
      ∀ x, (h x).1 = ContinuousMap.const (MilnorJoin G) x := by
  obtain ⟨h, hh⟩ := ContinuousMap.exists_homotopyEquiv_const (MilnorJoin G) X
  let e : homotopyFixedPoints G X ≃ₜ C(MilnorJoin G, X) :=
    (Equiv.ofBijective _ ⟨isEmbedding_val.injective, surjective_val⟩).toHomeomorphOfIsInducing
      isEmbedding_val.isInducing
  refine ⟨h.trans e.symm.toHomotopyEquiv, fun x => ?_⟩
  change (e.symm (h x)).1 = _
  rw [hh x]
  exact congrArg (fun f : C(MilnorJoin G, X) => f) (e.apply_symm_apply _)

/-- If a topological group has a homotopy fixed point for its action on itself by left
translations, then it is contractible: the orbit map of a point of the universal space, followed
by the homotopy fixed point, is a right translation of the group, and factors through a
contractible space. -/
theorem contractibleSpace_of_nonempty_self (h : Nonempty (homotopyFixedPoints G G)) :
    ContractibleSpace G := by
  obtain ⟨f, hf⟩ := h
  let s : C(G, MilnorJoin G) :=
    ⟨fun g => g • MilnorJoin.vertex 1, continuous_id.smul continuous_const⟩
  let r : C(G, G) := ⟨fun g => g * (f (MilnorJoin.vertex 1))⁻¹, continuous_mul_const _⟩
  have hid : ContinuousMap.id G =
      (r.comp (f.comp (ContinuousMap.id (MilnorJoin G)))).comp s := by
    ext g
    change g = f (g • MilnorJoin.vertex 1) * (f (MilnorJoin.vertex 1))⁻¹
    rw [hf, smul_eq_mul, mul_inv_cancel_right]
  rw [contractible_iff_id_nullhomotopic, hid]
  exact (((id_nullhomotopic (MilnorJoin G)).comp_right f).comp_right r).comp_left s

/-- For the trivial action the homotopy fixed points are the maps out of the classifying space
`BG = EG / G`: composition with the projection `EG → BG` is a continuous bijection from the
space of maps `BG → X` onto the homotopy fixed point space. -/
theorem exists_equiv_of_trivial (h : ∀ (g : G) (x : X), g • x = x) :
    ∃ Φ : C(MilnorJoin.Base G, X) ≃ homotopyFixedPoints G X, Continuous Φ ∧
      ∀ (φ : C(MilnorJoin.Base G, X)) (e : MilnorJoin G),
        (Φ φ).1 e = φ (MilnorJoin.proj G e) :=
  ⟨Equiv.ofBijective (ofBase h) (bijective_ofBase h), (ofBase h).continuous, fun _ _ => rfl⟩

/-- For the trivial action of a compact group the homotopy fixed point space is the space of
maps out of the classifying space, with its compact-open topology: composition with the
projection `EG → BG` is a homeomorphism. -/
theorem exists_homeomorph_of_trivial [CompactSpace G] (h : ∀ (g : G) (x : X), g • x = x) :
    ∃ Φ : C(MilnorJoin.Base G, X) ≃ₜ homotopyFixedPoints G X,
      ∀ (φ : C(MilnorJoin.Base G, X)) (e : MilnorJoin G),
        (Φ φ).1 e = φ (MilnorJoin.proj G e) :=
  ⟨(Equiv.ofBijective (ofBase h) (bijective_ofBase h)).toHomeomorphOfIsInducing
    (isInducing_ofBase h), fun _ _ => rfl⟩

end General

section Invariance

variable {G : Type u} {X Y : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]

/-- Two equivariant maps that are homotopic through equivariant maps induce homotopic maps of
homotopy fixed point spaces. -/
theorem exists_homotopic_of_equivariant_homotopy {φ₀ φ₁ : C(X, Y)}
    (h₀ : ∀ (g : G) (x : X), φ₀ (g • x) = g • φ₀ x)
    (h₁ : ∀ (g : G) (x : X), φ₁ (g • x) = g • φ₁ x) (H : ContinuousMap.Homotopy φ₀ φ₁)
    (hH : ∀ (t : I) (g : G) (x : X), H (t, g • x) = g • H (t, x)) :
    ∃ F₀ F₁ : C(homotopyFixedPoints G X, homotopyFixedPoints G Y),
      (∀ f, (F₀ f).1 = φ₀.comp f.1) ∧ (∀ f, (F₁ f).1 = φ₁.comp f.1) ∧ F₀.Homotopic F₁ :=
  ⟨map φ₀ h₀, map φ₁ h₁, fun _ => rfl, fun _ => rfl, ⟨mapHomotopy H hH h₀ h₁⟩⟩

/-- Homotopy invariance: an equivariant homotopy equivalence, with an equivariant homotopy
inverse and equivariant homotopies, induces a homotopy equivalence of homotopy fixed point
spaces. -/
theorem exists_homotopyEquiv_of_equivariant (φ : C(X, Y)) (ψ : C(Y, X))
    (hφ : ∀ (g : G) (x : X), φ (g • x) = g • φ x) (hψ : ∀ (g : G) (y : Y), ψ (g • y) = g • ψ y)
    (H : ContinuousMap.Homotopy (ψ.comp φ) (ContinuousMap.id X))
    (hH : ∀ (t : I) (g : G) (x : X), H (t, g • x) = g • H (t, x))
    (K : ContinuousMap.Homotopy (φ.comp ψ) (ContinuousMap.id Y))
    (hK : ∀ (t : I) (g : G) (y : Y), K (t, g • y) = g • K (t, y)) :
    ∃ h : ContinuousMap.HomotopyEquiv (homotopyFixedPoints G X) (homotopyFixedPoints G Y),
      ∀ f, (h f).1 = φ.comp f.1 := by
  have hψφ : ∀ (g : G) (x : X), (ψ.comp φ) (g • x) = g • (ψ.comp φ) x := fun g x => by
    rw [ContinuousMap.comp_apply, hφ, hψ, ContinuousMap.comp_apply]
  have hφψ : ∀ (g : G) (y : Y), (φ.comp ψ) (g • y) = g • (φ.comp ψ) y := fun g y => by
    rw [ContinuousMap.comp_apply, hψ, hφ, ContinuousMap.comp_apply]
  exact ⟨{ toFun := map φ hφ
           invFun := map ψ hψ
           left_inv := ⟨mapHomotopy H hH hψφ fun _ _ => rfl⟩
           right_inv := ⟨mapHomotopy K hK hφψ fun _ _ => rfl⟩ }, fun f => rfl⟩

/-- If a space contracts to a fixed point through equivariant maps, its homotopy fixed point
space is contractible. -/
theorem contractibleSpace_of_equivariant_contraction (x₀ : X) (hx₀ : ∀ g : G, g • x₀ = x₀)
    (H : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X x₀))
    (hH : ∀ (t : I) (g : G) (x : X), H (t, g • x) = g • H (t, x)) :
    ContractibleSpace (homotopyFixedPoints G X) :=
  (contractible_iff_id_nullhomotopic _).2 ⟨ofFixedPoints ⟨x₀, hx₀⟩,
    ⟨mapHomotopy H hH (fun _ _ => rfl) fun g _ => (hx₀ g).symm⟩⟩

end Invariance

section Examples

/-- The group `{±1}` has no homotopy fixed point for its action on itself by translations: it is
not connected. -/
theorem isEmpty_units_int_self : IsEmpty (homotopyFixedPoints ℤˣ ℤˣ) := by
  refine not_nonempty_iff.1 fun h => ?_
  have := contractibleSpace_of_nonempty_self h
  have hs : Subsingleton ℤˣ := PreconnectedSpace.trivial_of_discrete
  exact absurd (hs.elim 1 (-1)) (by decide)

/-- The origin is the only point of the complex plane that the rotations fix. -/
theorem fixedPoints_circle : fixedPoints Circle ℂ = {0} := by
  refine Subset.antisymm (fun z hz => ?_) (singleton_subset_iff.2 fun g => smul_zero g)
  have h1 := hz (-1)
  rw [Circle.smul_def] at h1
  have h2 : z + z = 0 := by
    nth_rw 1 [← h1]
    simp
  exact mem_singleton_iff.2 (by linear_combination h2 / 2)

/-- The constant map at a point of the complex plane other than the origin is not a homotopy
fixed point of the circle group. -/
theorem not_exists_eq_const_one_circle :
    ¬ ∃ f : homotopyFixedPoints Circle ℂ, f.1 = ContinuousMap.const (MilnorJoin Circle) 1 := by
  rw [exists_eq_const_iff, fixedPoints_circle]
  simp

/-- The first group coordinate of the universal space of the circle group, scaled by the first
weight, is a homotopy fixed point of the circle group acting on the complex plane by
rotations. -/
noncomputable def circleCoord : homotopyFixedPoints Circle ℂ :=
  ⟨MilnorJoin.circleCoord, MilnorJoin.circleCoord_smul⟩

/-- The rotations of the complex plane have a homotopy fixed point that does not come from a
fixed point: it is not a constant map. -/
theorem circleCoord_notMem_range_ofFixedPoints :
    circleCoord ∉ range (ofFixedPoints : fixedPoints Circle ℂ → homotopyFixedPoints Circle ℂ) := by
  rintro ⟨⟨z, hz⟩, h⟩
  have h1 : (z : ℂ) = MilnorJoin.circleCoord (MilnorJoin.vertex 1) :=
    congrArg (fun f : homotopyFixedPoints Circle ℂ =>
      (f.1 : C(MilnorJoin Circle, ℂ)) (MilnorJoin.vertex 1)) h
  have hz0 : z = 0 := by
    have hz' := hz
    rw [fixedPoints_circle] at hz'
    exact hz'
  rw [MilnorJoin.circleCoord_vertex, hz0] at h1
  simp at h1

/-- The homotopy fixed point space of the rotations of the complex plane is path connected:
every homotopy fixed point is joined to the constant map at the origin by scaling it. -/
theorem pathConnectedSpace_circle : PathConnectedSpace (homotopyFixedPoints Circle ℂ) := by
  let z : homotopyFixedPoints Circle ℂ := ofFixedPoints ⟨0, fun g => smul_zero g⟩
  have hj : ∀ g : homotopyFixedPoints Circle ℂ, Joined z g := fun g => by
    let γ : unitInterval → homotopyFixedPoints Circle ℂ := fun t =>
      ⟨⟨fun e => ((t : ℝ) : ℂ) * g.1 e, by fun_prop⟩, fun h e => by
        change ((t : ℝ) : ℂ) * g.1 (h • e) = h • (((t : ℝ) : ℂ) * g.1 e)
        rw [g.2 h e, Circle.smul_def, Circle.smul_def]
        simp only [smul_eq_mul]
        ring⟩
    have hγ : Continuous γ := by
      refine isEmbedding_val.continuous_iff.2 (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
      change Continuous fun p : unitInterval × MilnorJoin Circle => ((p.1 : ℝ) : ℂ) * g.1 p.2
      fun_prop
    refine ⟨⟨⟨γ, hγ⟩, ?_, ?_⟩⟩
    · refine Subtype.ext (ContinuousMap.ext fun e => ?_)
      change ((0 : ℝ) : ℂ) * g.1 e = 0
      simp
    · refine Subtype.ext (ContinuousMap.ext fun e => ?_)
      change ((1 : ℝ) : ℂ) * g.1 e = g.1 e
      simp
  exact ⟨⟨z⟩, fun x y => (hj x).symm.trans (hj y)⟩

/-- The homotopy fixed point space of the rotations of the complex plane is contractible: the
plane contracts to the origin through maps that commute with the rotations. -/
theorem contractibleSpace_circle : ContractibleSpace (homotopyFixedPoints Circle ℂ) := by
  refine contractibleSpace_of_equivariant_contraction (0 : ℂ) (fun g => smul_zero g)
    { toFun := fun p => ((1 - (p.1 : ℝ) : ℝ) : ℂ) * p.2
      continuous_toFun := by fun_prop
      map_zero_left := fun z => by simp
      map_one_left := fun z => by simp } fun t g z => ?_
  change ((1 - (t : ℝ) : ℝ) : ℂ) * (g • z) = g • (((1 - (t : ℝ) : ℝ) : ℂ) * z)
  rw [Circle.smul_def, Circle.smul_def]
  simp only [smul_eq_mul]
  ring

end Examples

section Simplicial

open CategoryTheory Simplicial HigherCat

/-- For a group acting on a set, both with the discrete topology, the homotopy fixed point
space and the simplicial homotopy fixed points of the constant simplicial sets have the same
points: the vertices of the simplicial set correspond to the points of the space by a bijection
under which the value at a vertex of the universal space is the underlying point, and both are
the fixed points of the action. -/
theorem exists_equiv_simplicial (Γ S : Type u) [Group Γ] [MulAction Γ S] [TopologicalSpace Γ]
    [DiscreteTopology Γ] [IsTopologicalGroup Γ] [TopologicalSpace S] [DiscreteTopology S]
    [ContinuousSMul Γ S] :
    ∃ e : (HigherCat.homotopyFixedPoints (discreteSSet Γ) (discreteSSet S)) _⦋0⦌ ≃
        homotopyFixedPoints Γ S,
      ∀ a, (e a).1 (MilnorJoin.vertex 1) = discreteSSet.toPoint
        ((HigherCat.homotopyFixedPoints.forget (discreteSSet Γ) (discreteSSet S)).app _ a) := by
  have hr := HigherCat.homotopyFixedPoints.range_forget_discreteSSet Γ S (Opposite.op ⦋0⦌)
  have hmem : ∀ a : (HigherCat.homotopyFixedPoints (discreteSSet Γ) (discreteSSet S)) _⦋0⦌,
      discreteSSet.toPoint ((HigherCat.homotopyFixedPoints.forget (discreteSSet Γ)
        (discreteSSet S)).app _ a) ∈ fixedPoints Γ S := fun a => by
    rw [← hr]
    exact mem_range_self a
  refine ⟨Equiv.ofBijective (fun a => ofFixedPoints ⟨_, hmem a⟩) ⟨fun a b h => ?_, fun f => ?_⟩,
    fun a => rfl⟩
  · exact HigherCat.homotopyFixedPoints.forget_discreteSSet_injective Γ S _
      (congrArg Subtype.val (isEmbedding_ofFixedPoints.injective h))
  · obtain ⟨x, rfl⟩ := surjective_ofFixedPoints f
    obtain ⟨a, ha⟩ : (x : S) ∈ range fun a : (HigherCat.homotopyFixedPoints (discreteSSet Γ)
        (discreteSSet S)) _⦋0⦌ => discreteSSet.toPoint ((HigherCat.homotopyFixedPoints.forget
          (discreteSSet Γ) (discreteSSet S)).app _ a) := by
      rw [hr]
      exact x.2
    exact ⟨a, congrArg ofFixedPoints (Subtype.ext ha)⟩

end Simplicial

end MulAction.homotopyFixedPoints
