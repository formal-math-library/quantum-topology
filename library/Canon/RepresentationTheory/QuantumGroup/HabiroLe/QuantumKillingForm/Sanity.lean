/-
Tests of the quantum Killing form.
-/
import Canon.RepresentationTheory.QuantumGroup.HabiroLe.QuantumKillingForm
import Canon.Hadic.Core.Sanity
import Canon.QuantumGroup.UhCore.Sanity
import Canon.QuantumGroup.UhTwistForm
import Canon.Lemmas.ComplementaryLemmas.HAdic.TensorPowerForm
import Canon.Lemmas.Hadic.GroupDoubleTwistUnique
import Canon.Lemmas.QuantumGroup.UhTwistFormOne
import Canon.Lemmas.RootSystem.RankOneWord

/-!
# Tests for the quantum Killing form

* The form dual to the clasp element of a core subalgebra is unique; for every presentation
  `c = ∑ c'(i) ⊗ c''(i)` it has the values `L(c''(i), c'(j)) = δ_(i,j)` and `x = ∑ L(x, c'(i)) c''(i)`;
  without a presentation, `L(x, (id ⊗̂ ψ)(c)) = ψ(x)` for linear forms `ψ`; its pairings with the ribbon
  element and with the inverse of it are the twist forms.
* In the double `D(G)` of a finite group it is `⟨x, y⟩ = ∑ x(a, b) y(b⁻¹, a⁻¹)` and nothing else.
* The closure of a tensor power contains the tensors of elements of the closure; it is everything for
  the algebra itself, and not everything for the scalars.
* The extension to tensor powers is unique; in order `0` it is the product of power series, in order
  `1` the form itself; for the form of `D(G)` over a field it exists in every order.
* The quantum Killing form of a simple Lie algebra is unique; its second argument runs through `X_h`;
  its pairings with the ribbon element and with the inverse are the twist forms of
  `QuantumGroup.UhSqrt.IsTwistForm`; for `𝔰𝔩₂` the pairing with `1` is the counit, so the zero form is
  none, and the form is not defined at `E`; the empty word gives none.
-/

namespace ComplementaryLemmas.QuantumKillingFormSanity

open PowerSeries QuantumGroup
open Hadic Hadic.CoreSanity

universe u v

section Core

variable {k : Type v} [CommRing k] {A : Type u} [Ring A] [Algebra k⟦X⟧ A]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
  {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {S : A →ₗ[k⟦X⟧] A} {R : completedTensor k A A}
  {g : A} {B : Subalgebra k⟦X⟧ A} {hB : IsCoreSubalgebra k Δ S R g B}
  {L L' : closure k (Subalgebra.toSubmodule B) →ₗ[k⟦X⟧] B →ₗ[k⟦X⟧] k⟦X⟧}

/-- At most one bilinear form is dual to the clasp element. -/
theorem isDualToClasp_unique (h : IsDualToClasp hB L) (h' : IsDualToClasp hB L') : L = L' := by
  obtain ⟨ι, c', c'', hc⟩ := hB.exists_presentation
  exact IsClaspForm.unique k hc.isTopologicalBasis_left (h ι c' c'' hc) (h' ι c' c'' hc)

/-- For a presentation `c = ∑ c'(i) ⊗ c''(i)` of the clasp element `L(c''(i), c'(j))` is `1` for
`i = j` and `0` otherwise. -/
theorem isDualToClasp_apply (h : IsDualToClasp hB L) {ι : Type u} [DecidableEq ι] {c' c'' : ι → B}
    (hc : IsClaspPresentation k S R B c' c'') (i j : ι)
    (x : closure k (Subalgebra.toSubmodule B)) (hx : (x : A) = c'' i) :
    L x (c' j) = if i = j then 1 else 0 := by
  have e : x = ⟨(c'' i : A), hx ▸ x.2⟩ := Subtype.ext hx
  rw [e]
  exact IsClaspForm.apply_apply k (h ι c' c'' hc) i j

/-- Every `x` in the closure of the core subalgebra is the sum `∑ L(x, c'(i)) c''(i)`. -/
theorem isDualToClasp_hasSum (h : IsDualToClasp hB L) {ι : Type u} {c' c'' : ι → B}
    (hc : IsClaspPresentation k S R B c' c'') (x : closure k (Subalgebra.toSubmodule B)) :
    HasSum k (fun i => L x (c' i) • (c'' i : A)) (x : A) :=
  IsClaspForm.hasSum_apply_smul k (h ι c' c'' hc) x

/-- The form without a presentation: if `y` is the slice `(id ⊗̂ ψ)(c)` of the clasp element by a
linear form `ψ`, then `L(x, y) = ψ(x)`. -/
theorem isDualToClasp_apply_slice (h : IsDualToClasp hB L) (ψ : A →ₗ[k⟦X⟧] k⟦X⟧) {y : B}
    (hy : (y : A) = completedTensorSliceLeft ψ (claspElement k S R))
    (x : closure k (Subalgebra.toSubmodule B)) : L x y = ψ x := by
  obtain ⟨ι, c', c'', hc⟩ := hB.exists_presentation
  have := hc.isTopologicalBasis_left.isAdicComplete
  have hb : IsZeroConvergent k fun j => ψ (c'' j : A) := hc.isZeroConvergent_right.map k ψ
  obtain ⟨u, hu⟩ := (hb.smul_right k c').exists_hasSum k
  obtain rfl : y = u := Subtype.ext (hy.trans (hc.coe_eq_slice ψ hu).symm)
  obtain ⟨a, ha⟩ := (h ι c' c'' hc).exists_hasSum x
  have h2 := (h ι c' c'' hc).hasSum_apply x a y _ ha hb hu
  have h3 := ha.map k ψ
  simp only [map_smul, smul_eq_mul] at h3
  exact h2.unique k h3

/-- The twist form of sign `ε` is the pairing with `r ^ ε`, for the ribbon element `r`. -/
theorem isTwistPartialMap_of_isDualToClasp (h : IsDualToClasp hB L) (ε : ℤˣ) :
    IsTwistPartialMap k hB ε
      ⟨Subalgebra.toSubmodule B, L ⟨twistElement k S R g ε, hB.twistElement_mem_closure k ε⟩⟩ := by
  refine ⟨rfl, fun ι c' c'' hc =>
    ⟨_, ⟨hc, (h ι c' c'' hc).existsUnique_hasSum, L, h ι c' c'' hc, rfl⟩, ?_⟩⟩
  rintro ⟨y, hy⟩ ⟨z, hz⟩ rfl
  rfl

end Core

section Power

variable {k : Type v} [CommRing k] {A : Type u} [Ring A] [Algebra k⟦X⟧ A] {B : Subalgebra k⟦X⟧ A}
  {L : closure k (Subalgebra.toSubmodule B) →ₗ[k⟦X⟧] B →ₗ[k⟦X⟧] k⟦X⟧}

/-- The tensors of elements of the closure of `B` lie in the closure of the tensor power of `B`. -/
theorem tprod_mem_powerClosure {n : ℕ} (x : Fin n → closure k (Subalgebra.toSubmodule B)) :
    toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun i => (x i : A)) ∈ powerClosure k B n := by
  choose w hw hs using fun i => exists_hasSum_nat_of_mem_closure (x i).2
  let t : MultilinearMap k⟦X⟧ (fun _ : Fin n => A) (completedPower k A n) :=
    (toCompletion k _).toLinearMap.compMultilinearMap (PiTensorProduct.tprod k⟦X⟧)
  intro m
  obtain ⟨F, hF⟩ := hasSum_multilinearMap k t hs m
  exact ⟨_, Submodule.sum_mem _ fun p _ => Submodule.subset_span ⟨fun i => ⟨w i (p i), hw i _⟩, rfl⟩,
    hF F (Finset.Subset.refl F)⟩

/-- For the algebra itself the closure of the tensor power is the completed tensor power. -/
theorem powerClosure_top (n : ℕ) : powerClosure k (⊤ : Subalgebra k⟦X⟧ A) n = ⊤ := by
  refine eq_top_iff.2 fun z _ m => ?_
  obtain ⟨s, y, rfl⟩ := exists_eq_toCompletion_add_smul k _ z m
  refine ⟨toCompletion k _ s, ?_, y, by rw [add_sub_cancel_left]⟩
  induction s using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun i => ⟨x i, Algebra.mem_top⟩, rfl⟩)
  | add s t hs ht =>
    rw [map_add]
    exact Submodule.add_mem _ (hs Submodule.mem_top) (ht Submodule.mem_top)

/-- The scalars `B = k⟦X⟧` in `A = k⟦X⟧ × k⟦X⟧`: the element `(1, 0)` of `A` does not lie in the
closure of `B`. -/
theorem tprod_notMem_powerClosure_bot [Nontrivial k] :
    toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun _ : Fin 1 => ((1, 0) : k⟦X⟧ × k⟦X⟧)) ∉
      powerClosure k (⊥ : Subalgebra k⟦X⟧ (k⟦X⟧ × k⟦X⟧)) 1 := by
  intro h
  let f : completedPower k (k⟦X⟧ × k⟦X⟧) 1 →ₗ[k⟦X⟧] k⟦X⟧ :=
    completedPowerForm k fun _ => LinearMap.fst k⟦X⟧ k⟦X⟧ k⟦X⟧ - LinearMap.snd k⟦X⟧ k⟦X⟧ k⟦X⟧
  obtain ⟨w, hw, y, hy⟩ := h 1
  have hw0 : f w = 0 := by
    have hle : Submodule.span k⟦X⟧ (Set.range fun x : Fin 1 → (⊥ : Subalgebra k⟦X⟧ (k⟦X⟧ × k⟦X⟧)) =>
        (toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun i => (x i : k⟦X⟧ × k⟦X⟧)) :
          completedPower k (k⟦X⟧ × k⟦X⟧) 1)) ≤ LinearMap.ker f := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨x, rfl⟩
      obtain ⟨c, hc⟩ := Algebra.mem_bot.1 (x 0).2
      change f _ = 0
      rw [completedPowerForm_tprod]
      simp [← hc]
    exact hle hw
  have h1 := congrArg f hy
  rw [map_sub, hw0, map_smul, completedPowerForm_tprod] at h1
  have h2 := congrArg constantCoeff h1
  simp at h2

/-- At most one form extends `L` to `n`-fold tensor powers. -/
theorem isTensorPowerForm_unique {n : ℕ}
    {T T' : powerClosure k B n →ₗ[k⟦X⟧] completedPower k B n →ₗ[k⟦X⟧] k⟦X⟧}
    (h : IsTensorPowerForm L T) (h' : IsTensorPowerForm L T') : T = T' :=
  h.unique h'

/-- In order `0` the extension is the product of `k⟦X⟧`: it takes the value `1` at the pair of units. -/
theorem isTensorPowerForm_zero
    {T : powerClosure k B 0 →ₗ[k⟦X⟧] completedPower k B 0 →ₗ[k⟦X⟧] k⟦X⟧} (h : IsTensorPowerForm L T)
    (z : powerClosure k B 0) (hz : (z : completedPower k A 0) = 1) : T z 1 = 1 := by
  have e : ∀ (C : Type u) [Ring C] [Algebra k⟦X⟧ C], (1 : completedPower k C 0) =
      toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun i => i.elim0) := fun C _ _ => by
    rw [← map_one (toCompletion k _), PiTensorProduct.one_def]
    congr 2
    exact funext fun i => i.elim0
  rw [e B, h.apply_tprod (fun i => i.elim0) _ z (by rw [hz, e A]; congr 2; exact funext fun i => i.elim0)]
  exact Finset.prod_of_isEmpty _

/-- In order `1` the extension is the form itself. -/
theorem isTensorPowerForm_one
    {T : powerClosure k B 1 →ₗ[k⟦X⟧] completedPower k B 1 →ₗ[k⟦X⟧] k⟦X⟧} (h : IsTensorPowerForm L T)
    (x : closure k (Subalgebra.toSubmodule B)) (y : B) (z : powerClosure k B 1)
    (hz : (z : completedPower k A 1) =
      toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun _ => (x : A))) :
    T z (toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun _ => y)) = L x y := by
  rw [h.apply_tprod (fun _ => x) (fun _ => y) z hz, Fin.prod_univ_one]

end Power

section Double

variable (k : Type) [CommRing k] (G : Type) [Group G] [Fintype G] [DecidableEq G]

attribute [local instance] GroupDouble.isAdicComplete

/-- In the double `D(G)` of a finite group the form `⟨x, y⟩ = ∑ x(a, b) y(b⁻¹, a⁻¹)` is dual to the
clasp element, and no other form is. -/
theorem isDualToClasp_groupDouble_iff
    {L : closure k (Subalgebra.toSubmodule (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)))
      →ₗ[k⟦X⟧] (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)) →ₗ[k⟦X⟧] k⟦X⟧} :
    IsDualToClasp (GroupDouble.isCoreSubalgebra k G) L ↔
      ∀ x y, L x y = ∑ p : G × G, (x : HopfAlgebra.GroupDouble k⟦X⟧ G) p *
        (y : HopfAlgebra.GroupDouble k⟦X⟧ G) (p.2⁻¹, p.1⁻¹) := by
  have hc := GroupDouble.isClaspPresentation k G
  obtain ⟨L₀, -, hL₀⟩ := hc.exists_isClaspForm_forall (φ := fun p : G × G =>
      ((LinearMap.proj p).comp (HopfAlgebra.GroupDouble.basis k⟦X⟧ G).equivFun.toLinearMap :
        HopfAlgebra.GroupDouble k⟦X⟧ G →ₗ[k⟦X⟧] k⟦X⟧)) (d := fun _ => 0)
    (isTopologicalBasis_of_linearEquiv_pi k
      (HopfAlgebra.GroupDouble.basis k⟦X⟧ G).equivFun.symm)
    (fun p q => by
      change (HopfAlgebra.GroupDouble.basis k⟦X⟧ G).equivFun
        (HopfAlgebra.GroupDouble.single k⟦X⟧ q.1 q.2) p = _
      change (HopfAlgebra.GroupDouble.basis k⟦X⟧ G).equivFun
        (HopfAlgebra.GroupDouble.basis k⟦X⟧ G q) p = _
      simp [eq_comm])
  have h0 : IsDualToClasp (GroupDouble.isCoreSubalgebra k G) L₀ := fun ι c' c'' h => hL₀ c' c'' h
  have e : L₀ = GroupDouble.claspForm k G :=
    IsClaspForm.unique k hc.isTopologicalBasis_left (hL₀ _ _ hc) (GroupDouble.isClaspForm_claspForm k G)
  refine ⟨fun h x y => ?_, fun h => ?_⟩
  · rw [isDualToClasp_unique h h0, e, GroupDouble.claspForm_apply]
  · have e' : L = L₀ := LinearMap.ext fun x => LinearMap.ext fun y => by
      rw [h, e, GroupDouble.claspForm_apply]
    exact e' ▸ h0

/-- Over a field this form of `D(G)` extends to all tensor powers. -/
theorem exists_isTensorPowerForm_groupDouble (k : Type) [Field k] (n : ℕ) :
    ∃ T, IsTensorPowerForm (GroupDouble.claspForm k G) (n := n) T :=
  exists_isTensorPowerForm (isTopologicalBasis_of_linearEquiv_pi k
    (HopfAlgebra.GroupDouble.basis k⟦X⟧ G).equivFun.symm) (GroupDouble.isClaspPresentation k G)
    (GroupDouble.isClaspForm_claspForm k G) n

end Double

section QuantumGroup

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {hC : C.IsSimple}
  {w : List I} {B B' : Subalgebra ℂ⟦X⟧ (UhSqrt ℂ C)}
  {L : Hadic.closure ℂ (Subalgebra.toSubmodule B) →ₗ[ℂ⟦X⟧] B →ₗ[ℂ⟦X⟧] ℂ⟦X⟧}

/-- The second argument of the quantum Killing form runs through `X_h`. -/
theorem mem_iff (h : IsQuantumKillingForm C hC w B L) (y : UhSqrt ℂ C) :
    y ∈ B ↔ y ∈ UhSqrt.coreSubmodule ℂ C w := by
  rw [← h.2.1]
  rfl

/-- There is at most one quantum Killing form. -/
theorem isQuantumKillingForm_unique
    {L' : Hadic.closure ℂ (Subalgebra.toSubmodule B') →ₗ[ℂ⟦X⟧] B' →ₗ[ℂ⟦X⟧] ℂ⟦X⟧}
    (h : IsQuantumKillingForm C hC w B L) (h' : IsQuantumKillingForm C hC w B' L') :
    B = B' ∧ ∀ (x : Hadic.closure ℂ (Subalgebra.toSubmodule B))
      (x' : Hadic.closure ℂ (Subalgebra.toSubmodule B')) (y : B) (y' : B'),
      (x : UhSqrt ℂ C) = x' → (y : UhSqrt ℂ C) = y' → L x y = L' x' y' := by
  obtain rfl : B = B' := Subalgebra.toSubmodule_injective (h.2.1.trans h'.2.1.symm)
  obtain ⟨-, -, hB, hL⟩ := h
  obtain ⟨-, -, hB', hL'⟩ := h'
  refine ⟨rfl, fun x x' y y' hx hy => ?_⟩
  rw [Subtype.ext hx, Subtype.ext hy, isDualToClasp_unique hL hL']

/-- The pairing with `r ^ ε`, for the ribbon element `r`, is the twist form of sign `ε`, with domain
`X_h`. -/
theorem isTwistForm_of_isQuantumKillingForm (h : IsQuantumKillingForm C hC w B L) (ε : ℤˣ)
    (r : Hadic.closure ℂ (Subalgebra.toSubmodule B))
    (hr : (r : UhSqrt ℂ C) = twistElement ℂ (UhB.antipode ℂ C (UhSqrt.parameter ℂ))
      (UhB.rMatrixOp ℂ C (UhSqrt.parameter ℂ) hC.1 w)
      (UhB.rootK ℂ C (UhSqrt.parameter ℂ) (-C.twoRho) : UhSqrt ℂ C) ε) :
    UhSqrt.IsTwistForm C hC w ε ⟨Subalgebra.toSubmodule B, L r⟩ := by
  obtain ⟨hw, hX, hB, hL⟩ := h
  have e : r = ⟨_, hB.twistElement_mem_closure ℂ ε⟩ := Subtype.ext hr
  rw [e]
  exact ⟨hw, B, hB, hX, isTwistPartialMap_of_isDualToClasp hL ε⟩

/-- For `𝔰𝔩₂` the pairing with `1` is the counit. -/
theorem apply_one [Subsingleton I] (h : IsQuantumKillingForm C hC w B L)
    (x : Hadic.closure ℂ (Subalgebra.toSubmodule B)) :
    L x 1 = UhB.counit ℂ C (UhSqrt.parameter ℂ) (x : UhSqrt ℂ C) := by
  obtain ⟨hw, -, hB, hL⟩ := h
  obtain rfl := hw.eq_singleton hC.2.2.choose
  exact isDualToClasp_apply_slice hL (UhB.counit ℂ C (UhSqrt.parameter ℂ)).toLinearMap
    (UhB.sliceLeft_counit_claspElement_singleton C _ hC.1 _).symm x

/-- For `𝔰𝔩₂` the zero form is no quantum Killing form. -/
theorem not_isQuantumKillingForm_zero [Subsingleton I] : ¬ IsQuantumKillingForm C hC w B 0 := by
  intro h
  have h1 := apply_one h ⟨1, fun n => ⟨1, one_mem B, 0, by rw [sub_self, smul_zero]⟩⟩
  exact zero_ne_one (h1.trans (map_one _))

/-- For `𝔰𝔩₂` the generator `E` does not lie in `X_h`: the form is only partially defined. -/
theorem E_notMem [Subsingleton I] (h : IsQuantumKillingForm C hC w B L) (i : I) :
    (UhB.E ℂ C _ i : UhSqrt ℂ C) ∉ B :=
  fun hE => UhCoreSanity.E_notMem ℂ C w i ((mem_iff h _).1 hE)

/-- The empty word gives no quantum Killing form. -/
theorem not_isQuantumKillingForm_nil : ¬ IsQuantumKillingForm C hC [] B L := fun h =>
  haveI : Nonempty I := ⟨hC.2.2.choose⟩
  C.not_isLongestWord_nil h.1

end QuantumGroup

end ComplementaryLemmas.QuantumKillingFormSanity
