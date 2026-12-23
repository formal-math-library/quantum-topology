import Canon.Topology.Knot.Khovanov.LeeInvariance
import Mathlib.Analysis.Complex.Basic

open Set

namespace QT.Witnesses.Topology.Knot.Khovanov.LeeInvariance

noncomputable section

/-- The axis-parallel box `[x₁, x₂] × [y₁, y₂]` (a segment when degenerate) on the integer grid. -/
def box (x₁ x₂ y₁ y₂ : ℤ) : Set (ℝ × ℝ) := Icc (x₁ : ℝ) x₂ ×ˢ Icc (y₁ : ℝ) y₂

lemma isClosed_box (x₁ x₂ y₁ y₂ : ℤ) : IsClosed (box x₁ x₂ y₁ y₂) :=
  isClosed_Icc.prod isClosed_Icc

lemma isConnected_box {x₁ x₂ y₁ y₂ : ℤ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    IsConnected (box x₁ x₂ y₁ y₂) :=
  (isConnected_Icc (by exact_mod_cast hx)).prod (isConnected_Icc (by exact_mod_cast hy))

/-- The interior of a box is the open box, the product of the open intervals `Ioo x₁ x₂` and
`Ioo y₁ y₂`. -/
lemma interior_box (x₁ x₂ y₁ y₂ : ℤ) :
    interior (box x₁ x₂ y₁ y₂) = Ioo (x₁ : ℝ) x₂ ×ˢ Ioo (y₁ : ℝ) y₂ := by
  rw [box, interior_prod_eq, interior_Icc, interior_Icc]

/-- The components of `⋃ i, P i` for pairwise disjoint, closed, connected pieces `P i`: one per
piece, `i ↦` the component of any point of `P i`. -/
theorem componentsEquiv {n : ℕ} (P : Fin n → Set (ℝ × ℝ)) (hc : ∀ i, IsClosed (P i))
    (hconn : ∀ i, IsConnected (P i)) (hd : Pairwise (Function.onFun Disjoint P)) :
    ∃ e : Fin n ≃ ConnectedComponents (⋃ i, P i),
      ∀ i (p : ℝ × ℝ) (hp : p ∈ P i), e i = ConnectedComponents.mk ⟨p, mem_iUnion.2 ⟨i, hp⟩⟩ := by
  classical
  set S := ⋃ i, P i
  have hex : ∀ q : S, ∃ i, q.1 ∈ P i := fun q => mem_iUnion.1 q.2
  let g : S → Fin n := fun q => Classical.choose (hex q)
  have hg : ∀ q : S, q.1 ∈ P (g q) := fun q => Classical.choose_spec (hex q)
  have hg_eq : ∀ (q : S) i, q.1 ∈ P i → g q = i := fun q i hi => by
    by_contra h
    exact Set.disjoint_left.1 (hd h) (hg q) hi
  have hpre : ∀ i, g ⁻¹' {i} = Subtype.val ⁻¹' P i := fun i => by
    ext q
    exact ⟨fun h => (show g q = i from h) ▸ hg q, fun h => hg_eq q i h⟩
  have hgc : Continuous g := by
    refine continuous_discrete_rng.2 fun i => ?_
    have : (g ⁻¹' {i})ᶜ = Subtype.val ⁻¹' ⋃ j ∈ ({i}ᶜ : Set (Fin n)), P j := by
      ext q
      simp only [mem_compl_iff, mem_preimage, mem_singleton_iff, mem_iUnion, exists_prop]
      exact ⟨fun h => ⟨g q, h, hg q⟩, fun ⟨j, hj, hq⟩ h => hj (h ▸ (hg_eq q j hq).symm)⟩
    rw [← isClosed_compl_iff, this]
    exact (Set.toFinite _).isClosed_biUnion (fun j _ => hc j) |>.preimage continuous_subtype_val
  have hsub : ∀ i (q : S), q.1 ∈ P i → Subtype.val ⁻¹' P i ⊆ connectedComponent q := by
    intro i q hq
    refine IsPreconnected.subset_connectedComponent ?_ hq
    refine (Topology.IsInducing.subtypeVal.isPreconnected_image).1 ?_
    rw [Subtype.image_preimage_coe, inter_eq_right.2 (subset_iUnion P i)]
    exact (hconn i).isPreconnected
  have hcc : ∀ i (q q' : S), q.1 ∈ P i → q'.1 ∈ P i →
      ConnectedComponents.mk q = ConnectedComponents.mk q' := fun i q q' hq hq' =>
    ConnectedComponents.coe_eq_coe'.2 (hsub i q' hq' hq)
  let pt : ∀ i, S := fun i =>
    ⟨(hconn i).nonempty.some, mem_iUnion.2 ⟨i, (hconn i).nonempty.some_mem⟩⟩
  refine ⟨{ toFun := fun i => ConnectedComponents.mk (pt i)
            invFun := hgc.connectedComponentsLift
            left_inv := fun i => by
              simp only [Continuous.connectedComponentsLift_apply_coe]
              exact hg_eq _ i (hconn i).nonempty.some_mem
            right_inv := fun k => by
              obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe k
              simp only [Continuous.connectedComponentsLift_apply_coe]
              exact hcc (g q) _ q (hconn _).nonempty.some_mem (hg q) }, fun i p hp => ?_⟩
  exact hcc i _ ⟨p, _⟩ (hconn i).nonempty.some_mem hp

/-- The move disc: the closed disc of radius `12` about `(6, 9)`, containing the three crossing
squares of either braid word drawn on the strands `x = 0, 6, 12`, `0 ≤ y ≤ 18`. -/
def moveDisc : Set (ℝ × ℝ) := {q | (q.1 - 6) ^ 2 + (q.2 - 9) ^ 2 ≤ 144}

lemma mem_interior_moveDisc {q : ℝ × ℝ} (h : (q.1 - 6) ^ 2 + (q.2 - 9) ^ 2 < 144) :
    q ∈ interior moveDisc :=
  mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset
    ((isOpen_lt (f := fun q : ℝ × ℝ => (q.1 - 6) ^ 2 + (q.2 - 9) ^ 2) (g := fun _ => (144 : ℝ))
      (by fun_prop) continuous_const).mem_nhds h) fun x (hx : _ < _) =>
      show (x.1 - 6) ^ 2 + (x.2 - 9) ^ 2 ≤ 144 from hx.le)

lemma not_mem_interior_moveDisc {q : ℝ × ℝ} (h : 144 < (q.1 - 6) ^ 2 + (q.2 - 9) ^ 2) :
    q ∉ interior moveDisc := fun hq =>
  have h' : q ∈ moveDisc := interior_subset hq
  absurd (show (q.1 - 6) ^ 2 + (q.2 - 9) ^ 2 ≤ 144 from h') (not_le.2 h)

lemma isClosedDisc_moveDisc : CurveDiagram.IsClosedDisc (ℝ × ℝ) moveDisc := by
  let E : ℂ ≃ₜ ℝ × ℝ := ((Homeomorph.smulOfNeZero (12 : ℝ) (by norm_num)).trans
    Complex.equivRealProdCLM.toHomeomorph).trans (Homeomorph.addRight ((6 : ℝ), (9 : ℝ)))
  refine ⟨fun z => E z, E.isEmbedding.comp Topology.IsEmbedding.subtypeVal, ?_⟩
  have key : ∀ z : ℂ, ((E z).1 - 6) ^ 2 + ((E z).2 - 9) ^ 2 = 144 * ‖z‖ ^ 2 := fun z => by
    simp [E, Complex.sq_norm, Complex.normSq_apply]; ring
  ext p
  simp only [mem_range, Subtype.exists, Metric.mem_closedBall, dist_zero_right]
  constructor
  · rintro ⟨z, hz, rfl⟩
    show ((E z).1 - 6) ^ 2 + ((E z).2 - 9) ^ 2 ≤ 144
    rw [key]; nlinarith [norm_nonneg z]
  · intro hp
    refine ⟨E.symm p, ?_, E.apply_symm_apply p⟩
    have := key (E.symm p); rw [E.apply_symm_apply] at this
    have hp' : (p.1 - 6) ^ 2 + (p.2 - 9) ^ 2 ≤ 144 := hp
    nlinarith [norm_nonneg (E.symm p)]

section Merge

open scoped TensorProduct

variable (R : Type*) [CommRing R] (A : Type*) [CommRing A] [Algebra R A]
  {ι κ μ : Type*} [Fintype ι] [DecidableEq κ] [DecidableEq μ]

/-- The merge along `f : ι → κ` on `⨂ A` for a commutative `R`-algebra `A`:
`⨂ᵢ wᵢ ↦ ⨂ₖ ∏_{f i = k} wᵢ`, as an algebra map. -/
def mergeAlgHom (f : ι → κ) : (⨂[R] _ : ι, A) →ₐ[R] ⨂[R] _ : κ, A :=
  PiTensorProduct.liftAlgHom
    ((MultilinearMap.mkPiAlgebra R ι (⨂[R] _ : κ, A)).compLinearMap fun i =>
      (PiTensorProduct.singleAlgHom (R := R) (A := fun _ : κ => A) (f i)).toLinearMap)
    (by simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
        Pi.one_apply, AlgHom.toLinearMap_apply, map_one, Finset.prod_const_one])
    (by
      intro x y
      simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
        Pi.mul_apply, AlgHom.toLinearMap_apply, map_mul, Finset.prod_mul_distrib])

lemma mergeAlgHom_single [DecidableEq ι] (f : ι → κ) (i : ι) (a : A) :
    mergeAlgHom R A f (PiTensorProduct.singleAlgHom (R := R) (A := fun _ : ι => A) i a) =
      PiTensorProduct.singleAlgHom (R := R) (A := fun _ : κ => A) (f i) a := by
  change PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra R ι (⨂[R] _ : κ, A)).compLinearMap
    fun j => (PiTensorProduct.singleAlgHom (R := R) (A := fun _ : κ => A) (f j)).toLinearMap)
      (PiTensorProduct.singleAlgHom (R := R) (A := fun _ : ι => A) i a) = _
  rw [PiTensorProduct.singleAlgHom_apply, PiTensorProduct.lift.tprod,
    MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj, ← PiTensorProduct.one_def]
  · simp

theorem mergeAlgHom_comp [Fintype κ] (f : ι → κ) (g : κ → μ) :
    (mergeAlgHom R A g).comp (mergeAlgHom R A f) = mergeAlgHom R A (g ∘ f) := by
  classical
  ext i a
  rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, mergeAlgHom_single,
    mergeAlgHom_single, mergeAlgHom_single, Function.comp_apply]

/-- Khovanov's merges compose: `m_g ∘ m_f = m_{g ∘ f}`. -/
theorem khovanov_mulAlong_comp [Fintype κ] (f : ι → κ) (g : κ → μ) :
    Khovanov.mulAlong R g ∘ₗ Khovanov.mulAlong R f = Khovanov.mulAlong R (g ∘ f) :=
  congrArg AlgHom.toLinearMap (mergeAlgHom_comp R (DualNumber R) f g)

/-- Lee's merge is the merge of `A′ = LeeAlgebra R`, read on `V = DualNumber R`. -/
lemma lee_mulAlong_eq (f : ι → κ) :
    Khovanov.Lee.mulAlong (R := R) f =
      (PiTensorProduct.congr fun _ : κ => Khovanov.Lee.equiv R).symm.toLinearMap ∘ₗ
        (mergeAlgHom R (Khovanov.LeeAlgebra R) f).toLinearMap ∘ₗ
          (PiTensorProduct.congr fun _ : ι => Khovanov.Lee.equiv R).toLinearMap :=
  LinearMap.ext fun _ => rfl

/-- Lee's merges compose: `m′_g ∘ m′_f = m′_{g ∘ f}`. -/
theorem lee_mulAlong_comp [Fintype κ] (f : ι → κ) (g : κ → μ) :
    Khovanov.Lee.mulAlong (R := R) g ∘ₗ Khovanov.Lee.mulAlong (R := R) f =
      Khovanov.Lee.mulAlong (R := R) (g ∘ f) := by
  rw [lee_mulAlong_eq, lee_mulAlong_eq, lee_mulAlong_eq,
    ← mergeAlgHom_comp R (Khovanov.LeeAlgebra R) f g]
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    AlgHom.toLinearMap_apply, AlgHom.comp_apply]

end Merge

end

end QT.Witnesses.Topology.Knot.Khovanov.LeeInvariance
