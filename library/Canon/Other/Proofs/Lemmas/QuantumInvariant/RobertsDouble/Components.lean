import Canon.Other.Proofs.Lemmas.Manifold.ComponentInduction
import Canon.Other.Proofs.Lemmas.Manifold.DoubleComponents
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorph
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.Components
import Canon.Other.Proofs.Manifold.Surgery.Presentation
import Canon.Other.Proofs.QuantumInvariant.TuraevViro.StateSum

/-!
# State sums and doubles of manifolds that need not be connected

The `SO(3)` state sum and the number `v + t - e` of interior vertices, tetrahedra and edges are
multiplicative, respectively additive, over the parts of a triangulation, and the parts of a
double are doubles. So a formula which gives the state sum as a power of a constant with this
exponent times a multiplicative invariant of the double holds of every manifold as soon as it
holds of the connected ones.

## Main results

* `Canon.GluedTriangulation.so3TuraevViroSum_eq_mul_restrict`;
* `Canon.so3TuraevViroSum_eq_of_connected`.
-/

noncomputable section

open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Canon

namespace GluedTriangulation

variable {M : Type*} [TopologicalSpace M] (T : GluedTriangulation M)

/-- The exponent `v + t - e` of a triangulation: interior vertices, tetrahedra, edges. -/
def defectExponent : ℤ :=
  (T.numInteriorVertices : ℤ) + Nat.card T.Tetrahedron - Nat.card T.Edge

theorem mem_so3AdmissibleColorings {r : ℕ} {c : T.Edge → ℕ} :
    c ∈ T.so3AdmissibleColorings r ↔ T.IsAdmissibleColoring r c ∧ ∀ e, Even (c e) := by
  simp only [so3AdmissibleColorings, admissibleColorings, Finset.mem_filter, Fintype.mem_piFinset,
    Finset.mem_Iic]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.1.1, h.1⟩, h.2⟩⟩

/-- A triangulation of the empty space has no tetrahedron. -/
theorem isEmpty_tetrahedron [IsEmpty M] : IsEmpty T.Tetrahedron :=
  ⟨fun t => isEmptyElim (T.homeomorph (Quot.mk _ (TetrahedralGluing.barycentre _ t)))⟩

/-- The state sum of a triangulation of the empty space is `1` and its exponent is `0`. -/
theorem eq_one_of_isEmpty [IsEmpty M] (r : ℕ) (q : ℂˣ) :
    T.so3TuraevViroSum r q = 1 ∧ T.defectExponent = 0 := by
  have := T.isEmpty_tetrahedron
  have : IsEmpty T.Edge := ⟨fun e => Quot.ind (β := fun _ => False) (fun a => isEmptyElim a.1) e⟩
  have : IsEmpty T.Face := ⟨fun e => Quot.ind (β := fun _ => False) (fun a => isEmptyElim a.1) e⟩
  have : IsEmpty T.InteriorVertex :=
    ⟨fun e => Quot.ind (β := fun _ => False) (fun a => isEmptyElim a.1) e.1⟩
  have hc : T.so3AdmissibleColorings r = {isEmptyElim} := by
    ext c
    rw [Finset.mem_singleton, mem_so3AdmissibleColorings]
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ => ⟨⟨isEmptyElim, isEmptyElim⟩, isEmptyElim⟩⟩
  exact ⟨by simp [so3TuraevViroSum, hc, spinNetworkTerm, numInteriorVertices],
    by simp [defectExponent, numInteriorVertices]⟩

variable [T2Space M] (U V : Opens M) (hU : IsClosed (U : Set M)) (hV : IsClosed (V : Set M))
  (hUV : IsCompl (U : Set M) (V : Set M))

omit [T2Space M] in
include hUV in
theorem mapsInto_compl (t : T.Tetrahedron) : T.MapsInto V t ↔ ¬ T.MapsInto U t := by
  rw [MapsInto, MapsInto, ← SetLike.mem_coe, ← SetLike.mem_coe, hUV.symm.eq_compl, mem_compl_iff]

include hUV in
/-- Exponents add over the parts of a triangulation. -/
theorem defectExponent_eq_add_restrict :
    T.defectExponent = (T.restrict U hU).defectExponent + (T.restrict V hV).defectExponent := by
  have hv : Nat.card T.InteriorVertex = Nat.card (T.restrict U hU).InteriorVertex +
      Nat.card (T.restrict V hV).InteriorVertex :=
    (Nat.card_congr (T.interiorVertexSplit (T.MapsInto U) (T.MapsInto V)
    (T.mapsInto_partner U hU) (T.mapsInto_partner V hV) (T.mapsInto_compl U V hUV))).symm.trans
      Nat.card_sum
  have ht : Nat.card T.Tetrahedron = Nat.card (T.restrict U hU).Tetrahedron +
      Nat.card (T.restrict V hV).Tetrahedron :=
    (Nat.card_congr (T.tetrahedronSplit (T.MapsInto U) (T.MapsInto V)
    (T.mapsInto_partner U hU) (T.mapsInto_partner V hV) (T.mapsInto_compl U V hUV))).symm.trans
      Nat.card_sum
  have he : Nat.card T.Edge = Nat.card (T.restrict U hU).Edge +
      Nat.card (T.restrict V hV).Edge :=
    (Nat.card_congr (T.edgeSplit (T.MapsInto U) (T.MapsInto V)
    (T.mapsInto_partner U hU) (T.mapsInto_partner V hV) (T.mapsInto_compl U V hUV))).symm.trans
      Nat.card_sum
  rw [defectExponent, numInteriorVertices, hv, ht, he]
  show _ = ((T.restrict U hU).numInteriorVertices : ℤ) + _ - _ +
    (((T.restrict V hV).numInteriorVertices : ℤ) + _ - _)
  unfold numInteriorVertices
  push_cast
  ring

include hUV in
/-- The state sum is multiplicative over the parts of a triangulation. -/
theorem so3TuraevViroSum_eq_mul_restrict (r : ℕ) (q : ℂˣ) :
    T.so3TuraevViroSum r q =
      (T.restrict U hU).so3TuraevViroSum r q * (T.restrict V hV).so3TuraevViroSum r q := by
  have hp := T.mapsInto_compl U V hUV
  set A := T.restrict U hU
  set B := T.restrict V hV
  let _ : Fintype A.Tetrahedron := A.toTetrahedralGluing.fintype
  let _ : Fintype B.Tetrahedron := B.toTetrahedralGluing.fintype
  let εE : A.Edge ⊕ B.Edge ≃ T.Edge :=
    T.edgeSplit _ _ (T.mapsInto_partner U hU) (T.mapsInto_partner V hV) hp
  let εF : A.Face ⊕ B.Face ≃ T.Face :=
    T.faceSplit _ _ (T.mapsInto_partner U hU) (T.mapsInto_partner V hV) hp
  let εT : A.Tetrahedron ⊕ B.Tetrahedron ≃ T.Tetrahedron :=
    T.tetrahedronSplit _ _ (T.mapsInto_partner U hU) (T.mapsInto_partner V hV) hp
  have hv : T.numInteriorVertices = A.numInteriorVertices + B.numInteriorVertices :=
    (Nat.card_congr (T.interiorVertexSplit _ _ (T.mapsInto_partner U hU) (T.mapsInto_partner V hV)
      hp)).symm.trans Nat.card_sum
  have hterm : ∀ c : T.Edge → ℕ, T.spinNetworkTerm q c =
      A.spinNetworkTerm q (fun e => c (εE (.inl e))) *
        B.spinNetworkTerm q (fun e => c (εE (.inr e))) := by
    intro c
    have hF₁ : ∀ f, T.thetaWeight q c (εF (.inl f)) =
        A.thetaWeight q (fun e => c (εE (.inl e))) f := fun f => by
      induction f using Quot.ind with | mk a => rfl
    have hF₂ : ∀ f, T.thetaWeight q c (εF (.inr f)) =
        B.thetaWeight q (fun e => c (εE (.inr e))) f := fun f => by
      induction f using Quot.ind with | mk a => rfl
    rw [spinNetworkTerm, spinNetworkTerm, spinNetworkTerm, ← εE.prod_comp, ← εF.prod_comp,
      ← εT.prod_comp, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp only [hF₁, hF₂]
    rw [div_mul_div_comm]
    congr 1
    exact mul_mul_mul_comm _ _ _ _
  have hsum : ∑ c ∈ T.so3AdmissibleColorings r, T.spinNetworkTerm q c =
      (∑ c ∈ A.so3AdmissibleColorings r, A.spinNetworkTerm q c) *
        ∑ c ∈ B.so3AdmissibleColorings r, B.spinNetworkTerm q c := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij' (fun c _ => (fun e => c (εE (.inl e)), fun e => c (εE (.inr e))))
      (fun p _ => Sum.elim p.1 p.2 ∘ εE.symm) (fun c hc => ?_) (fun p hp' => ?_)
      (fun c _ => funext fun e => ?_) (fun p _ => by simp) fun c _ => hterm c
    · obtain ⟨⟨h, ht⟩, he⟩ := T.mem_so3AdmissibleColorings.1 hc
      exact Finset.mem_product.2
        ⟨A.mem_so3AdmissibleColorings.2 ⟨⟨fun _ => h _, fun t => ht t.1⟩, fun _ => he _⟩,
          B.mem_so3AdmissibleColorings.2 ⟨⟨fun _ => h _, fun t => ht t.1⟩, fun _ => he _⟩⟩
    · obtain ⟨h₁, h₂⟩ := Finset.mem_product.1 hp'
      obtain ⟨⟨a₁, b₁⟩, c₁⟩ := A.mem_so3AdmissibleColorings.1 h₁
      obtain ⟨⟨a₂, b₂⟩, c₂⟩ := B.mem_so3AdmissibleColorings.1 h₂
      refine T.mem_so3AdmissibleColorings.2 ⟨⟨fun e => ?_, fun t => ?_⟩, fun e => ?_⟩
      · obtain ⟨e' | e', rfl⟩ := εE.surjective e <;> simp [a₁, a₂]
      · obtain ⟨t' | t', rfl⟩ := εT.surjective t
        · have hE : ∀ a b h, εE.symm (T.edge t'.1 a b h) = .inl (A.edge t' a b h) := fun a b h =>
            εE.symm_apply_eq.2 rfl
          show IsAdmissibleSextuple r _ _ _ _ _ _
          simpa [Function.comp_apply, show εT (.inl t') = t'.1 from rfl, hE] using b₁ t'
        · have hE : ∀ a b h, εE.symm (T.edge t'.1 a b h) = .inr (B.edge t' a b h) := fun a b h =>
            εE.symm_apply_eq.2 rfl
          show IsAdmissibleSextuple r _ _ _ _ _ _
          simpa [Function.comp_apply, show εT (.inr t') = t'.1 from rfl, hE] using b₂ t'
      · obtain ⟨e' | e', rfl⟩ := εE.surjective e <;> simp [c₁, c₂]
    · obtain ⟨e' | e', rfl⟩ := εE.surjective e <;> simp
  rw [so3TuraevViroSum, so3TuraevViroSum, so3TuraevViroSum, hsum, hv, mul_add, pow_add]
  ring

end GluedTriangulation

/-- Let `F` be an invariant of closed oriented manifolds which is `1` on empty manifolds and
multiplicative on disjoint unions. If for connected manifolds the state sum of every triangulation
is `η ^ (v + t - e)` times `F` of every double, then this holds of all compact manifolds. -/
theorem so3TuraevViroSum_eq_of_connected {r : ℕ} {q : ℂˣ} {η : ℂ} (hη : η ≠ 0)
    (F : ClosedOrientedManifold 3 → ℂ)
    (hFempty : ∀ X : ClosedOrientedManifold 3, IsEmpty X.carrier → F X = 1)
    (hFunion : ∀ X Y Z : ClosedOrientedManifold 3,
      AreOrientedHomeomorphic (Y.disjointUnion Z).orientation X.orientation → F X = F Y * F Z)
    (hconn : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [ConnectedSpace M]
      (o : ManifoldOrientation (𝓡∂ 3) M) (D : ClosedOrientedManifold 3),
      IsDouble o D.orientation → ∀ T : GluedTriangulation M,
        T.so3TuraevViroSum r q = η ^ T.defectExponent * F D)
    (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (o : ManifoldOrientation (𝓡∂ 3) M) {D : ClosedOrientedManifold 3}
    (hD : IsDouble o D.orientation) (T : GluedTriangulation M) :
    T.so3TuraevViroSum r q = η ^ T.defectExponent * F D := by
  induction hn : Nat.card (ConnectedComponents M) using Nat.strong_induction_on
    generalizing M D with
  | _ n ih =>
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x⟩⟩
  · obtain ⟨h₁, h₂⟩ := T.eq_one_of_isEmpty r q
    obtain ⟨i, j, h⟩ := hD
    have : IsEmpty D.carrier := ⟨fun z => by
      rcases (h.union_eq.symm ▸ mem_univ z : z ∈ range i ∪ range j) with ⟨y, -⟩ | ⟨y, -⟩ <;>
        exact isEmptyElim y⟩
    rw [h₁, h₂, hFempty D this, zpow_zero, mul_one]
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) M
  have := finite_connectedComponents M
  let U : Opens M := ⟨connectedComponent x, isOpen_connectedComponent⟩
  let V : Opens M := ⟨(connectedComponent x)ᶜ, isClosed_connectedComponent.isOpen_compl⟩
  have hU : IsClosed (U : Set M) := isClosed_connectedComponent
  have hV : IsClosed (V : Set M) := isOpen_connectedComponent.isClosed_compl
  have : CompactSpace U := isCompact_iff_compactSpace.1 hU.isCompact
  have : CompactSpace V := isCompact_iff_compactSpace.1 hV.isCompact
  have : ConnectedSpace U := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  obtain ⟨i, j, h⟩ := hD
  obtain ⟨W, hW, hWeq, hDU⟩ := h.exists_isDouble_part U hU
  obtain ⟨W', hW', hW'eq, hDV⟩ := h.exists_isDouble_part V hV
  have hWW : IsCompl (W : Set D.carrier) (W' : Set D.carrier) := by
    rw [hW'eq, hWeq, show (V : Set M) = (U : Set M)ᶜ from rfl, ← h.compl_image_union_image]
    exact isCompl_compl
  obtain ⟨e, -, he⟩ := D.exists_diffeomorph_parts hW hW' hWW
  have hF : F D = F (D.part W hW) * F (D.part W' hW') := hFunion _ _ _
    ⟨e.toHomeomorph, isTopologicallyOrientationPreserving_of_mdifferentiable
      (e.mdifferentiable (by simp)) he⟩
  have h₁ := hconn U (o.restrict U) (D.part W hW) hDU (T.restrict U hU)
  have h₂ := ih _ (hn ▸ natCard_connectedComponents_compl_lt x) V (o.restrict V)
    (D := D.part W' hW') hDV (T.restrict V hV) rfl
  rw [T.so3TuraevViroSum_eq_mul_restrict U V hU hV isCompl_compl,
    T.defectExponent_eq_add_restrict U V hU hV isCompl_compl, h₁, h₂, hF, zpow_add₀ hη]
  ring

end Canon

end
