/-
The SO(3) state sum depends only on the interior of the triangulated manifold.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.GluingChain
import Canon.Bridge.Proofs.TuraevViro.NoReversedEdge
import Canon.Bridge.Proofs.TuraevViro.PlainInterior
import Canon.Bridge.Proofs.TuraevViro.PlainSum
import Canon.Lemmas.Topology.TetrahedralGluing.ConeVertices
import Canon.Lemmas.TopManifold.FiniteHomogeneity
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.Instances
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.MoveInvariance

/-!
# Independence of the triangulation

Two triangulations by glued tetrahedra of compact 3-manifolds with homeomorphic connected
interiors, ideal or not, have one `SO(3)` state sum at odd levels.  Off its vertices the gluing
without marks is the interior less the vertices that are not ideal.  1–4 moves on both sides make
these as many, a homeomorphism of the interior matches them, and gluings homeomorphic off their
vertices are joined by moves that keep the sum.

## Main results

* `TuraevViro.GluedTetrahedra.turaevViroSO3_eq_of_offVertices`
* `TuraevViro.GluedTetrahedra.turaevViroSO3_eq_of_interior_homeomorph`
-/

noncomputable section

open Set Topology
open scoped Manifold

namespace TetrahedralGluing

variable {ι R : Type} [CommRing R] [Fintype ι] [Nonempty ι] {w : ι → R} {h : ι → ι → ι → R}
  {t : ι → ι → ι → ι → ι → ι → R} {κ η : R}

open Patch in
/-- **Adding vertices.**  By 1–4 moves any number of vertices is added, each dividing the sum of
the gluing with all vertices marked by the vertex factor. -/
theorem exists_addVertices (H : Canon.RobertsDouble.IsMoveSystem w h t κ) (hη : η * κ = 1)
    {σ : Type} [Finite σ] [Nonempty σ] {K : TetrahedralGluing σ} (hK : K.HasNoReversedEdge) :
    ∀ n : ℕ, ∃ (σ' : Type) (_ : Finite σ') (_ : Nonempty σ') (L : TetrahedralGluing σ'),
      (n ≠ 0 → Nontrivial σ') ∧ L.HasNoReversedEdge ∧
      MarkedGluing.colouringSum w h t η ⟨K, fun _ => True⟩ =
        η ^ n * MarkedGluing.colouringSum w h t η ⟨L, fun _ => True⟩ ∧
      ∃ (φ : L.space ≃ₜ K.space) (A : Set K.space), A.Finite ∧ A.ncard = n ∧
        Disjoint A (range fun x : σ × Fin 4 => K.vertex x.1 x.2) ∧
        φ '' range (fun x : σ' × Fin 4 => L.vertex x.1 x.2) =
          A ∪ range fun x : σ × Fin 4 => K.vertex x.1 x.2
  | 0 => ⟨σ, ‹_›, ‹_›, K, fun h => absurd rfl h, hK, by simp, Homeomorph.refl _, ∅, finite_empty,
      ncard_empty _, empty_disjoint _, by simp⟩
  | n + 1 => by
    obtain ⟨σ', hfin, hne, L, -, hL, hsum, φ, A, hA, hAn, hAV, hφ⟩ := exists_addVertices H hη hK n
    obtain ⟨τ, hτ, C, e, π, hC, ψ, p, hp, hψ⟩ := exists_cone_relabel L (Classical.arbitrary σ')
    refine ⟨τ ⊕ Fin 4, inferInstance, inferInstance, coneTetrahedra.assemble C,
      fun _ => ⟨.inr 0, .inr 1, by simp⟩, hL.cone hC, ?_, ψ.trans φ, insert (φ p) A,
      hA.insert _, ?_, ?_, ?_⟩
    · have hmark : (⟨tetrahedron.assemble C, fun _ => True⟩ : MarkedGluing) =
          tetrahedron.withMarks C (fun _ => True) ((· ≠ 4) ∘ oneVertex) := by
        refine congrArg (MarkedGluing.mk (tetrahedron.assemble C)) (funext ?_)
        rintro ⟨s | s, a⟩
        · rfl
        · exact (eq_true (show oneVertex (s, a) ≠ 4 from (Fin.castSucc_lt_last a).ne)).symm
      have hrel := MarkedGluing.colouringSum_relabel (w := w) (h := h) (t := t) H L
        (fun _ => True) e π (fun _ => True) (fun _ => Iff.rfl) η
      rw [hC, hmark, MarkedGluing.colouringSum_oneFour H hη C _ _ (by simp)] at hrel
      rw [hsum, ← hrel, pow_succ, mul_assoc]
      refine congrArg (η ^ n * ·) ?_
      show η ^ Nat.card ((coneTetrahedra.assemble C).UnmarkedVertex
          (coneTetrahedra.withMarks C (fun _ => True) ((· ≠ 4) ∘ fourVertex)).mark) * _ =
        η * (η ^ Nat.card ((coneTetrahedra.assemble C).UnmarkedVertex fun _ => True) * _)
      rw [natCard_unmarkedVertex_cone, natCard_unmarkedVertex_true, pow_one, pow_zero, one_mul]
      rfl
    · rw [ncard_insert_of_notMem (fun hm => hp ?_) hA, hAn]
      rw [← φ.injective.mem_set_image, hφ]
      exact .inl hm
    · refine disjoint_insert_left.2 ⟨fun hm => hp ?_, hAV⟩
      rw [← φ.injective.mem_set_image, hφ]
      exact .inr hm
    · rw [show ⇑(ψ.trans φ) = φ ∘ ψ from rfl, image_comp, hψ, image_insert_eq, hφ, insert_union]

end TetrahedralGluing

namespace TuraevViro.GluedTetrahedra

open Canon Canon.RobertsDouble

/-- A space openly embedded in the interior of a 3-manifold is a 3-manifold. -/
theorem nonempty_chartedSpace_of_isOpenEmbedding {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {f : Y → X} (hf : IsOpenEmbedding f)
    (h : range f ⊆ Canon.manifoldInterior 3 X) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y) := by
  choose e he using fun y => h ⟨y, rfl⟩
  let c := fun y : Y =>
    (@IsOpenEmbedding.toOpenPartialHomeomorph _ _ _ _ f hf ⟨y⟩).trans (e y)
  exact ⟨{ atlas := range c
           chartAt := c
           mem_chart_source := fun y => ⟨mem_univ _, he y⟩
           chart_mem_atlas := fun y => mem_range_self y }⟩

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M]

omit [T2Space M] [CompactSpace M] in
/-- The complement of the boundary is the set of points with Euclidean charts. -/
theorem compl_boundary_eq : (TopManifold.boundary 3 M)ᶜ = Canon.manifoldInterior 3 M := by
  rw [TopManifold.boundary_eq_other_of_chartedSpace, Canon.manifoldBoundary, compl_compl]

omit [T2Space M] [CompactSpace M] in
/-- The complement of the boundary is open. -/
theorem isOpen_compl_boundary : IsOpen (TopManifold.boundary 3 M)ᶜ := by
  rw [compl_boundary_eq]
  refine isOpen_iff_mem_nhds.2 fun x ⟨c, hc⟩ =>
    Filter.mem_of_superset (c.open_source.mem_nhds hc) fun y hy => ⟨c, hy⟩

/-- A compact space charted over the half-space is a manifold with boundary. -/
theorem isTopologicalManifoldWithBoundary_of_compact :
    Canon.IsTopologicalManifoldWithBoundary 3 M :=
  haveI : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
  ⟨inferInstance, ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M,
    fun x => ⟨chartAt _ x, mem_chart_source _ x⟩⟩

variable {ι : Type} [Fintype ι] [Nonempty ι] {w : ι → ℂ} {h : ι → ι → ι → ℂ}
  {t : ι → ι → ι → ι → ι → ι → ℂ} {κ η : ℂ}

/-- **A gluing off its vertices in a space.**  When the plain gluing below height one, that is off
its marked vertices, is a copy of a space `Y`, then after further 1–4 moves the gluing without
marks is, off its vertices, `Y` less as many points as it has unmarked vertices. -/
theorem exists_gluing_offVertices_of_homeomorph (G : Canon.TetrahedralGluing)
    [Nonempty G.Tetrahedron] (hG : G.plain.HasNoReversedEdge) {Y : Type} [TopologicalSpace Y]
    (χ : Y ≃ₜ {z : G.plain.space // G.plain.rootHeight G.plainRoots z < 1})
    (H : IsMoveSystem w h t κ) (hη : η * κ = 1) (n : ℕ) :
    ∃ (σ : Type) (_ : Finite σ) (_ : Nontrivial σ) (L : TetrahedralGluing σ),
      L.HasNoReversedEdge ∧
      TetrahedralGluing.MarkedGluing.colouringSum w h t η ⟨G.plain, fun _ => True⟩ =
        η ^ (n + 1) * TetrahedralGluing.MarkedGluing.colouringSum w h t η ⟨L, fun _ => True⟩ ∧
      ∃ B : Set Y, B.Finite ∧ B.ncard = Nat.card G.InteriorVertex + (n + 1) ∧
        Nonempty (↥(range fun x : σ × Fin 4 => L.vertex x.1 x.2)ᶜ ≃ₜ ↥Bᶜ) := by
  classical
  obtain ⟨σ, hfin, -, L, hnt, hL, hsum, φ, A, hA, hAn, hAV, hφ⟩ :=
    TetrahedralGluing.exists_addVertices H hη (σ := G.Tetrahedron) (K := G.plain) hG (n + 1)
  refine ⟨σ, hfin, hnt (Nat.succ_ne_zero n), L, hL, hsum, ?_⟩
  set V := range fun x : G.Tetrahedron × Fin 4 => G.plain.vertex x.1 x.2
  have hlt : ∀ z, z ∉ V → G.plain.rootHeight G.plainRoots z < 1 := fun z hz =>
    (G.plain.rootHeight_lt_one_iff G.plainRoots z).2 fun c _ h => hz ⟨c, h.symm⟩
  -- the points of the space that become vertices
  refine ⟨χ ⁻¹' {z | z.1 ∈ A ∪ V}, ?_, ?_, ?_⟩
  · exact ((hA.union (finite_range _)).preimage Subtype.val_injective.injOn).preimage
      χ.injective.injOn
  · rw [← ncard_image_of_injective _ χ.injective, image_preimage_eq _ χ.surjective,
      ← ncard_image_of_injective _ Subtype.val_injective]
    have : Subtype.val '' {z : {z : G.plain.space // G.plain.rootHeight G.plainRoots z < 1} |
        z.1 ∈ A ∪ V} = A ∪ {z | G.plain.rootHeight G.plainRoots z < 1 ∧ z ∈ V} := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨z, hz | hz, rfl⟩
        exacts [.inl hz, .inr ⟨z.2, hz⟩]
      · rintro z (hz | hz)
        · exact ⟨⟨z, hlt z fun hzV => hAV.ne_of_mem hz hzV rfl⟩, .inl hz, rfl⟩
        · exact ⟨⟨z, hz.1⟩, .inr hz.2, rfl⟩
    rw [this, ncard_union_eq (hAV.mono_right fun z hz => hz.2) hA
      ((finite_range _).subset fun z hz => hz.2), hAn, G.ncard_unmarked_plainVertices, add_comm]
  · refine ⟨Homeomorph.trans (φ.subtype (q := fun z => z ∉ A ∪ V) fun z => ?_) ?_⟩
    · show z ∉ range _ ↔ φ z ∉ A ∪ V
      rw [← hφ, φ.injective.mem_set_image]
    · exact
        { toFun := fun z => ⟨χ.symm ⟨z.1, hlt z.1 fun h => z.2 (.inr h)⟩, fun h =>
            z.2 (by simpa using h)⟩
          invFun := fun b => ⟨(χ b.1).1, b.2⟩
          left_inv := fun z => by simp
          right_inv := fun b => Subtype.ext (χ.symm_apply_apply b.1)
          continuous_toFun := by fun_prop
          continuous_invFun := by fun_prop }

/-- The plain gluing of a triangulated 3-manifold reverses no edge, and below height one it is the
interior of the manifold. -/
theorem exists_plain_homeomorph_interior (T : GluedTetrahedra M) :
    T.toOtherGluing.plain.HasNoReversedEdge ∧
      Nonempty (↥(TopManifold.boundary 3 M)ᶜ ≃ₜ {z : T.toOtherGluing.plain.space //
        T.toOtherGluing.plain.rootHeight T.toOtherGluing.plainRoots z < 1}) := by
  set G := T.toOtherGluing
  let e₀ : G.GluedSpace ≃ₜ M := T.otherSpaceHomeomorph.symm.trans T.homeo
  have hM : Canon.IsTopologicalManifoldWithBoundary 3 M :=
    isTopologicalManifoldWithBoundary_of_compact
  have := hM.secondCountable
  have hX : Canon.IsTopologicalManifoldWithBoundary 3 G.GluedSpace :=
    ⟨e₀.isEmbedding.t2Space, e₀.isEmbedding.secondCountableTopology, fun y => by
      obtain ⟨c, hc⟩ := hM.exists_chart (e₀ y)
      exact ⟨e₀.toOpenPartialHomeomorph.trans c, by simpa using hc⟩⟩
  refine ⟨G.hasNoReversedEdge_plain_of_manifold hX, ?_⟩
  obtain ⟨θ⟩ := G.nonempty_homeomorph_compl_truncationTriangles
  have hbd : e₀ '' (G.truncationTriangles)ᶜ = (TopManifold.boundary 3 M)ᶜ := by
    rw [image_compl_eq e₀.bijective, G.image_truncationTriangles_eq_manifoldBoundary e₀ hM,
      TopManifold.boundary_eq_other_of_chartedSpace]
  exact ⟨((Homeomorph.setCongr hbd).symm.trans (e₀.image _).symm).trans θ⟩

variable {M' : Type} [TopologicalSpace M'] [T2Space M'] [CompactSpace M']
  [ChartedSpace (EuclideanHalfSpace 3) M']

/-- **Independence of the triangulation, from a gluing off its vertices.**  Let a triangulation
of any space have a plain gluing that reverses no edge and is, below height one, the connected
interior of a compact 3-manifold.  Its `SO(3)` state sums at odd levels are those of every
triangulation of that manifold. -/
theorem turaevViroSO3_eq_of_offVertices {N : Type} [TopologicalSpace N] (T : GluedTetrahedra N)
    (hT : T.toOtherGluing.plain.HasNoReversedEdge)
    [ConnectedSpace ↥(TopManifold.boundary 3 M')ᶜ]
    (χ : ↥(TopManifold.boundary 3 M')ᶜ ≃ₜ {z : T.toOtherGluing.plain.space //
      T.toOtherGluing.plain.rootHeight T.toOtherGluing.plainRoots z < 1})
    (T' : GluedTetrahedra M') {r : ℕ} (hodd : Odd r) (hr : 3 ≤ r)
    (A : ℂˣ) (hA : IsPrimitiveRoot A (2 * r)) :
    T.turaevViroSO3 r A = T'.turaevViroSO3 r A := by
  obtain ⟨hR', ⟨χ'⟩⟩ := T'.exists_plain_homeomorph_interior
  have hne : ∀ (G : Canon.TetrahedralGluing), G.plain.space → Nonempty G.Tetrahedron := fun G z =>
    ⟨(Quot.exists_rep z).choose.1⟩
  have := hne _ (χ (Classical.arbitrary _)).1
  have := hne _ (χ' (Classical.arbitrary _)).1
  have hprim : IsPrimitiveRoot (A : ℂ) (2 * r) := IsPrimitiveRoot.coe_units_iff.2 hA
  have hq : IsPrimitiveRoot (((A ^ 2 : ℂˣ) : ℂ)) r := by
    rw [Units.val_pow_eq_pow_val]
    exact hprim.pow (by omega) rfl
  have H : HasMoveIdentities r (A ^ 2) (so3TuraevViroEta r (A ^ 2) ^ 2)⁻¹ :=
    hasMoveIdentities_of_odd hodd hr (hq.pow_of_coprime 2 (Nat.coprime_two_left.2 hodd))
  have hη : so3TuraevViroEta r (A ^ 2) ^ 2 * (so3TuraevViroEta r (A ^ 2) ^ 2)⁻¹ = 1 := by
    refine mul_inv_cancel₀ (pow_ne_zero 2 (div_ne_zero (fun h0 => ?_) (mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by positivity))))))
    refine hq.pow_ne_one_of_pos_of_lt (l := 2) (by norm_num) (by omega) ?_
    rw [sub_eq_zero, Units.val_inv_eq_inv_val] at h0
    rw [sq]
    nth_rw 2 [h0]
    exact mul_inv_cancel₀ (Units.ne_zero _)
  have : Nonempty (Colour r) := ⟨⟨0, by simp⟩⟩
  obtain ⟨σ, hfin, hnt, L, hL, hsum, B, hB, hBn, ⟨a⟩⟩ :=
    exists_gluing_offVertices_of_homeomorph T.toOtherGluing hT χ H hη (Nat.card T'.Vertex)
  obtain ⟨σ', hfin', hnt', L', hL', hsum', B', hB', hBn', ⟨a'⟩⟩ :=
    exists_gluing_offVertices_of_homeomorph T'.toOtherGluing hR' χ' H hη (Nat.card T.Vertex)
  -- move the one finite set onto the other
  obtain ⟨_⟩ := nonempty_chartedSpace_of_isOpenEmbedding
    (f := (Subtype.val : ↥(TopManifold.boundary 3 M')ᶜ → M'))
    isOpen_compl_boundary.isOpenEmbedding_subtypeVal (Subtype.range_coe.trans compl_boundary_eq).subset
  obtain ⟨b⟩ := TopManifold.nonempty_homeomorph_compl_of_finite (E := EuclideanSpace ℝ (Fin 3))
    (by simp) hB hB' (by
      rw [hBn, hBn', ← Nat.card_congr T.otherVertexEquiv, ← Nat.card_congr T'.otherVertexEquiv]
      omega)
  obtain ⟨_⟩ := nonempty_chartedSpace_of_isOpenEmbedding (Y := ↥Bᶜ)
    (f := fun x => x.1.1)
    (isOpen_compl_boundary.isOpenEmbedding_subtypeVal.comp
      hB.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal) (by
      rintro _ ⟨x, rfl⟩
      exact compl_boundary_eq.subset x.1.2)
  let := a.symm.chartedSpace (H := EuclideanSpace ℝ (Fin 3))
  have hmove := TetrahedralGluing.markedEquivalent_of_homeomorph hL hL'
    (a.trans (b.trans a'.symm))
  rw [T.turaevViroSO3_eq_colouringSum (by omega), T'.turaevViroSO3_eq_colouringSum (by omega),
    hsum, hsum', hmove.colouringSum_eq H hη, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
  congr 2
  omega

/-- **Independence of the triangulation.**  Triangulations of compact 3-manifolds with
homeomorphic connected interiors have one `SO(3)` state sum at odd levels. -/
theorem turaevViroSO3_eq_of_interior_homeomorph [ConnectedSpace ↥(TopManifold.boundary 3 M')ᶜ]
    (hMM' : Nonempty (↥(TopManifold.boundary 3 M)ᶜ ≃ₜ ↥(TopManifold.boundary 3 M')ᶜ))
    (T : GluedTetrahedra M) (T' : GluedTetrahedra M') {r : ℕ} (hodd : Odd r) (hr : 3 ≤ r)
    (A : ℂˣ) (hA : IsPrimitiveRoot A (2 * r)) :
    T.turaevViroSO3 r A = T'.turaevViroSO3 r A := by
  obtain ⟨g⟩ := hMM'
  obtain ⟨hT, ⟨χ⟩⟩ := T.exists_plain_homeomorph_interior
  exact T.turaevViroSO3_eq_of_offVertices hT (g.symm.trans χ) T' hodd hr A hA

end TuraevViro.GluedTetrahedra

end
