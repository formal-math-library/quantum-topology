import Canon.Other.Proofs.Lemmas.TQFT.Morse.Cylinder
import Canon.Other.Proofs.Lemmas.TQFT.Morse.Examples
import Canon.Other.Proofs.TQFT.Disc
import Canon.Other.Proofs.TQFT.Morse.ElementaryOperator
import Canon.Other.Proofs.Lemmas.TQFT.Morse.SlabBoundary

/-!
# Slabs of cylinders and discs

The one-interval subdivision of an adapted function, the elementary operator of a cylinder over
any closed one-manifold and of the disc growing at a minimum, and the boundary circle of the disc
as a level.

## Main results

* `single_subdivision`: the subdivision `0 < 1`;
* `exists_isElementaryOperator_cylinder`: a cylinder transports;
* `mapHomeomorph_symm_trans`: transports compose;
* `exists_isElementaryOperator_disc`: the disc has an elementary operator.
-/

namespace Canon.MorseExample

noncomputable section

open Set Canon.TQFT Canon.Manifold
open scoped TensorProduct _root_.Manifold ContDiff

universe u

/-- The subdivision by a single interval. -/
theorem single_subdivision {X Y : ClosedOrientedManifold 1} {W : Bordism X Y} {f : W.carrier → ℝ}
    (hf : IsAdaptedMorseFunction (collarModel 1) f W.inBoundary W.outBoundary)
    (h : (∀ x, ¬ IsCriticalPoint (collarModel 1) f x) ∨
      ∃! x, IsCriticalPoint (collarModel 1) f x) :
    IsMorseSubdivision (collarModel 1) f ![(0 : ℝ), 1] where
  strictMono := Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; norm_num
  first := rfl
  last := rfl
  regular i x hx := by
    have := hf.criticalValue_mem_Ioo hx
    fin_cases i
    · exact this.1.ne'
    · exact this.2.ne
  mem_Icc x _ := hf.mem_Icc x
  separates := h.imp (fun h => ⟨rfl, h⟩) fun ⟨x, hx, hu⟩ i => by
    fin_cases i
    exact ⟨x, ⟨hx, hf.criticalValue_mem_Ioo hx⟩, fun y hy => hu y hy.1⟩

/-- The bottom of the cylinder as a level of the height. -/
abbrev cylinderBottom (X : ClosedOrientedManifold 1) :
    X.carrier ≃ₜ cylinderHeight X ⁻¹' {(0 : ℝ)} :=
  cylinderLevel X 0 (by norm_num)

/-- The top of the cylinder as a level of the height. -/
abbrev cylinderTop (X : ClosedOrientedManifold 1) :
    X.carrier ≃ₜ cylinderHeight X ⁻¹' {(1 : ℝ)} :=
  cylinderLevel X 1 (by norm_num)

instance (X : ClosedOrientedManifold 1) :
    Finite (ConnectedComponents (cylinderHeight X ⁻¹' {(0 : ℝ)})) :=
  Finite.of_equiv _ (Labelling.componentsEquiv (cylinderBottom X))

instance (X : ClosedOrientedManifold 1) :
    Finite (ConnectedComponents (cylinderHeight X ⁻¹' {(1 : ℝ)})) :=
  Finite.of_equiv _ (Labelling.componentsEquiv (cylinderTop X))

variable {k : Type u} [CommRing k] (C : CommFrobeniusAlgebra k)

/-- A cylinder over a closed one-manifold transports each tensor to the other end. -/
theorem exists_isElementaryOperator_cylinder (X : ClosedOrientedManifold 1) :
    ∃ V, IsElementaryOperator C (cylinderHeight X) 0 1 V ∧
      ∀ w, V (labelledTensor.mapHomeomorph (cylinderBottom X) w) =
        labelledTensor.mapHomeomorph (cylinderTop X) w := by
  obtain ⟨e, he⟩ := slab_components (X := X)
  have hnc := not_isCriticalPoint_cylinderHeight (X := X)
  let a := Classical.arbitrary (Labelling X.carrier)
  let l₀ := Labelling.push (cylinderBottom X) a
  let l₁ := Labelling.push (cylinderTop X) a
  have hS : componentCount (cylinderHeight X ⁻¹' Icc (0 : ℝ) 1) = componentCount X.carrier :=
    (Nat.card_congr e).symm
  have h₀ : componentCount (cylinderHeight X ⁻¹' {(0 : ℝ)}) = componentCount X.carrier :=
    (Labelling.componentCount_eq (cylinderBottom X)).symm
  have h₁ : componentCount (cylinderHeight X ⁻¹' {(1 : ℝ)}) = componentCount X.carrier :=
    (Labelling.componentCount_eq (cylinderTop X)).symm
  let σ : Labelling (cylinderHeight X ⁻¹' Icc (0 : ℝ) 1) := ((finCongr hS).trans a).trans e
  obtain ⟨V, hV⟩ := exists_padded_map (k := k) (V := C.obj.X) (r := componentCount X.carrier)
    (p := 0) (q := 0) h₀ h₁ LinearMap.id l₀ l₁
  refine ⟨V, ⟨isMorseFunction_cylinderHeight, fun p hp => absurd hp (hnc p),
    ⟨fun p hp => absurd hp.1 (hnc p), fun ⟨p, hp⟩ => absurd hp.1 (hnc p)⟩,
    boundary_values_of_zero_one boundary_values_cylinder (by simp) (by simp),
    ends_subset_closure_cylinder, zero_lt_one,
    componentCount X.carrier, Or.inl ⟨hS, h₀, h₁, l₀, l₁, σ, fun x => ?_, fun x => ?_, hV⟩⟩,
    fun w => labelledTensor.ext_of_apply l₁ ?_⟩
  · rw [min_eq_left (x.2.le.trans h₀.le)]
    obtain ⟨z, hz⟩ := ConnectedComponents.surjective_coe (a (Fin.cast h₀ x))
    have : l₀ x = ConnectedComponents.mk (cylinderBottom X z) := by
      show Labelling.componentsEquiv _ (a (Fin.cast h₀ x)) = _
      rw [← hz]; rfl
    rw [this]
    have h2 : σ.symm (ConnectedComponents.mk (slabBase X 0 (by norm_num) z)) =
        Fin.cast (h₀.trans hS.symm) x := by
      rw [Equiv.symm_apply_eq]
      show _ = e (a (Fin.cast h₀ x))
      rw [← hz, he 0 (by norm_num) z]
    exact congrArg Fin.val h2
  · rw [min_eq_left (x.2.le.trans h₁.le)]
    obtain ⟨z, hz⟩ := ConnectedComponents.surjective_coe (a (Fin.cast h₁ x))
    have : l₁ x = ConnectedComponents.mk (cylinderTop X z) := by
      show Labelling.componentsEquiv _ (a (Fin.cast h₁ x)) = _
      rw [← hz]; rfl
    rw [this]
    have h2 : σ.symm (ConnectedComponents.mk (slabBase X 1 (by norm_num) z)) =
        Fin.cast (h₁.trans hS.symm) x := by
      rw [Equiv.symm_apply_eq]
      show _ = e (a (Fin.cast h₁ x))
      rw [← hz, he 1 (by norm_num) z]
    exact congrArg Fin.val h2
  · rw [hV]
    simp [l₀, l₁, labelledTensor.mapHomeomorph_apply_push]

/-- Transporting along `σ` and then along `σ.symm.trans e` is transporting along `e`. -/
theorem mapHomeomorph_symm_trans {A : Type*} [AddCommGroup A] [Module k A] {M N P : Type*}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    [Finite (ConnectedComponents M)] [Finite (ConnectedComponents N)]
    [Finite (ConnectedComponents P)] (σ : M ≃ₜ N) (e : M ≃ₜ P) (w : labelledTensor k A M) :
    labelledTensor.mapHomeomorph (σ.symm.trans e) (labelledTensor.mapHomeomorph σ w) =
      labelledTensor.mapHomeomorph e w := by
  let a := Classical.arbitrary (Labelling M)
  have hp : Labelling.push (σ.symm.trans e) (Labelling.push σ a) = Labelling.push e a :=
    Equiv.ext fun i => by
      simp only [Labelling.push, Equiv.trans_apply, finCongr_apply, Fin.cast_cast]
      generalize a _ = c
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      exact congrArg ConnectedComponents.mk (congrArg e (σ.symm_apply_apply x))
  refine labelledTensor.ext_of_apply (Labelling.push (σ.symm.trans e) (Labelling.push σ a)) ?_
  rw [labelledTensor.mapHomeomorph_apply_push, labelledTensor.mapHomeomorph_apply_push, hp,
    labelledTensor.mapHomeomorph_apply_push, TensorPower.cast_cast]

/-- The boundary of the disc, as the level at which a function takes a value. -/
theorem exists_rim_homeomorph {f : CollaredDisc → ℝ} {c : ℝ}
    (h : f ⁻¹' {c} = CollaredDisc.collar '' {p : Circle × EuclideanHalfSpace 1 | p.2 = 0}) :
    ∃ d : Circle ≃ₜ f ⁻¹' {c}, ∀ z, (d z : CollaredDisc) = CollaredDisc.collar (z, 0) := by
  let g : Circle → f ⁻¹' {c} := fun y =>
    ⟨CollaredDisc.collar (y, 0), h ▸ mem_image_of_mem _ rfl⟩
  have hg : Continuous g :=
    (CollaredDisc.isOpenEmbedding_collar.continuous.comp (by fun_prop)).subtype_mk _
  have hgb : Function.Bijective g := by
    refine ⟨fun a b hab => congrArg Prod.fst
      (CollaredDisc.isOpenEmbedding_collar.injective (congrArg Subtype.val hab)), fun q => ?_⟩
    obtain ⟨⟨y, s⟩, hs, hy⟩ := (h ▸ q.2 : q.1 ∈ CollaredDisc.collar '' {p | p.2 = 0})
    cases hs
    exact ⟨y, Subtype.ext hy⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hgb) hg, fun _ => rfl⟩

/-- The height `(1 + ‖z‖²) / 2` is adapted to the disc as a bordism into the circle. -/
theorem isAdaptedMorseFunction_discFrom :
    IsAdaptedMorseFunction (collarModel 1) (CollaredDisc.height 1) discFrom.inBoundary
      discFrom.outBoundary := by
  have e0 : discFrom.inBoundary = (∅ : Set CollaredDisc) := range_eq_empty _
  have e1 : discFrom.outBoundary =
      CollaredDisc.collar '' {p : Circle × EuclideanHalfSpace 1 | p.2 = 0} :=
    Set.ext fun q => ⟨fun ⟨z, hz⟩ => ⟨(z, 0), rfl, hz⟩,
      fun ⟨⟨z, s⟩, hs, hq⟩ => ⟨z, by cases hs; exact hq⟩⟩
  rw [e0, e1]
  exact CollaredDisc.isAdaptedMorseFunction_height_one

/-- The height `(1 - ‖z‖²) / 2` is adapted to the disc as a bordism out of the circle. -/
theorem isAdaptedMorseFunction_discTo :
    IsAdaptedMorseFunction (collarModel 1) (CollaredDisc.height (-1)) discTo.inBoundary
      discTo.outBoundary := by
  have e1 : discTo.outBoundary = (∅ : Set CollaredDisc) := range_eq_empty _
  have e0 : discTo.inBoundary =
      CollaredDisc.collar '' {p : Circle × EuclideanHalfSpace 1 | p.2 = 0} :=
    Set.ext fun q => ⟨fun ⟨z, hz⟩ => ⟨(z, 0), rfl, hz⟩,
      fun ⟨⟨z, s⟩, hs, hq⟩ => ⟨z, by cases hs; exact hq⟩⟩
  rw [e0, e1]
  exact CollaredDisc.isAdaptedMorseFunction_height_neg_one

/-- The disc growing at a minimum has an elementary operator. -/
theorem exists_isElementaryOperator_disc
    [Finite (ConnectedComponents (CollaredDisc.height 1 ⁻¹' {(0 : ℝ)}))]
    [Finite (ConnectedComponents (CollaredDisc.height 1 ⁻¹' {(1 : ℝ)}))] :
    ∃ V, IsElementaryOperator C (CollaredDisc.height 1) 0 1 V := by
  have h := CollaredDisc.isAdaptedMorseFunction_height_one
  have : IsEmpty (CollaredDisc.height 1 ⁻¹' {(0 : ℝ)}) :=
    ⟨fun z => notMem_empty z.1 (h.preimage_zero ▸ z.2)⟩
  have : ConnectedSpace (CollaredDisc.height 1 ⁻¹' {(1 : ℝ)}) := by
    rw [h.preimage_one]
    exact isConnected_iff_connectedSpace.1 isConnected_rim
  have := connectedSpace_disc_slab (c := 1) (Or.inl rfl)
  have := finite_of_connected (M := CollaredDisc.height 1 ⁻¹' Icc (0 : ℝ) 1)
  have hS := componentCount_of_connected (M := CollaredDisc.height 1 ⁻¹' Icc (0 : ℝ) 1)
  obtain ⟨V, hV⟩ := exists_padded_map (k := k) (V := C.obj.X) (r := 0) (p := 0) (q := 1)
    (componentCount_of_isEmpty (M := CollaredDisc.height 1 ⁻¹' {(0 : ℝ)}))
    (componentCount_of_connected (M := CollaredDisc.height 1 ⁻¹' {(1 : ℝ)})) (unitPower C)
    (Classical.arbitrary _) (Classical.arbitrary _)
  refine ⟨V, h.isMorse, fun x hx => ⟨(h.criticalValue_mem_Ioo hx).1.ne',
    (h.criticalValue_mem_Ioo hx).2.ne⟩, ⟨fun x hx y hy =>
      (CollaredDisc.existsUnique_isCriticalPoint_height one_ne_zero).unique hx.1 hy.1,
    fun _ => by
      rw [componentCount_of_isEmpty (M := CollaredDisc.height 1 ⁻¹' {(0 : ℝ)}),
        componentCount_of_connected (M := CollaredDisc.height 1 ⁻¹' {(1 : ℝ)})]
      exact zero_ne_one⟩,
    boundary_values_of_zero_one (boundary_values_disc (Or.inr rfl) fun z hz =>
      (Set.ext_iff.1 h.preimage_one z).2 hz) (by simp) (by simp),
    ends_subset_closure_disc h.mem_Icc fun z hz => hz.elim (fun e =>
        (h.preimage_zero.subset e).elim)
      (h.preimage_one.subset ·),
    zero_lt_one, 0, Or.inr (Or.inl ⟨hS, componentCount_of_isEmpty, componentCount_of_connected,
      _, _, Classical.arbitrary _, fun x => ?_, fun y => ?_, hV⟩)⟩
  · have := componentCount_of_isEmpty (M := CollaredDisc.height 1 ⁻¹' {(0 : ℝ)})
    have := x.2
    omega
  · rw [Nat.min_zero]
    have : ∀ z : Fin (componentCount (CollaredDisc.height 1 ⁻¹' Icc (0 : ℝ) 1)),
        (z : ℕ) = 0 := fun z => by have := z.2; omega
    exact this _

end

end Canon.MorseExample
