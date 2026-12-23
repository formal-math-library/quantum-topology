/-
Tests for the category `Rep(G)`.
-/
import Canon.QuantumGroup.ClassicalRep
import Canon.Lemmas.QuantumGroup.ClassicalRepExamples
import Canon.Lemmas.QuantumGroup.ClassicalWeights
import Mathlib.Analysis.Complex.Basic

/-!
# Tests for `Rep(G)`

* Every `G`: a representation of `U(𝔤)` underlies an object exactly when it is locally
  finite-dimensional and spanned by the vectors whose weights lie in the weight lattice; the
  weight spaces are independent; a vector has weight `x` when `h_μ` multiplies it by `μ x`; the
  morphisms are all the equivariant linear maps and nothing more; the trivial module of any
  dimension is an object.
* `SL₂`: the defining module is an object with weights `1` and `-1`, on which `e` raises the
  weight; the Verma module of highest weight `0`, spanned by weight vectors of integral weights,
  is not an object, since it is not locally finite; a projection that commutes with the Cartan
  subalgebra only is no morphism.
* A torus: every weight gives a one-dimensional object; the character `μ ↦ μ(1) / 2` of the
  Cartan subalgebra gives none, its weight being outside the lattice, and a Jordan block gives none,
  since a torus acts by diagonalisable maps.
-/

noncomputable section

open CategoryTheory

namespace QuantumGroup.ClassicalRepSanity

open ReductiveDatum ReductiveDatum.envelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

section General

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ) (k : Type u) [Field k] [CharZero k]

/-- A representation underlies an object exactly when it is locally finite-dimensional and the
vectors with weights in the lattice span it. -/
theorem exists_object_iff (V : Type u) [AddCommGroup V] [Module k V]
    (ρ : G.envelopingAlgebra k →ₐ[k] Module.End k V) :
    (∃ (X : ClassicalRep G k) (e : V ≃ₗ[k] X.V), ∀ a v, e (ρ a v) = X.ρ a (e v)) ↔
      (∀ v : V, ∃ N : Submodule k V, v ∈ N ∧ Module.Finite k N ∧ ∀ a, ∀ w ∈ N, ρ a w ∈ N) ∧
        Submodule.span k {v : V | ∃ x : Λ, ∀ μ : Λ →+ ℤ,
          ρ (ι G k (lieAlgebra.h G k μ)) v = (μ x : k) • v} = ⊤ := by
  constructor
  · rintro ⟨X, e, he⟩
    refine ⟨fun v => ?_, ?_⟩
    · obtain ⟨N, hv, hN, hρ⟩ := X.locallyFinite (e v)
      refine ⟨N.comap e.toLinearMap, hv, ?_, fun a w hw => ?_⟩
      · exact Module.Finite.of_injective
          ((e.toLinearMap ∘ₗ Submodule.subtype _).codRestrict N fun w => w.2)
          fun a b h => Subtype.ext (e.injective (congrArg (fun w : N => (w : X.V)) h :))
      · change e (ρ a w) ∈ N
        rw [he]
        exact hρ a _ hw
    · refine Submodule.eq_top_iff'.2 fun v => ?_
      have h : e v ∈ ⨆ x, X.weight x := X.iSup_weightSpace ▸ Submodule.mem_top
      rw [← e.symm_apply_apply v]
      generalize e v = u at h ⊢
      induction h using Submodule.iSup_induction' with
      | mem x w hw =>
        refine Submodule.subset_span ⟨x, fun μ => e.injective ?_⟩
        rw [he, map_smul, e.apply_symm_apply]
        exact mem_weightSpace.1 hw μ
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  · rintro ⟨hfin, hspan⟩
    refine ⟨⟨V, ρ, hfin, top_le_iff.1 (hspan.ge.trans (Submodule.span_le.2 ?_))⟩,
      LinearEquiv.refl k V, fun _ _ => rfl⟩
    rintro v ⟨x, hx⟩
    exact Submodule.mem_iSup_of_mem x (mem_weightSpace.2 hx)

/-- A vector has weight `x` exactly when every `h_μ` multiplies it by `μ x`. -/
theorem mem_weight_iff (X : ClassicalRep G k) (x : Λ) (v : X.V) :
    v ∈ X.weight x ↔ ∀ μ : Λ →+ ℤ, X.ρ (ι G k (lieAlgebra.h G k μ)) v = (μ x : k) • v :=
  mem_weightSpace

/-- The weight spaces are independent: the weight of a nonzero weight vector is unique. -/
theorem iSupIndep_weight (X : ClassicalRep G k) : iSupIndep X.weight :=
  iSupIndep_weightSpace X.ρ

/-- A morphism commutes with `U(𝔤)`. -/
theorem hom_apply {X Y : ClassicalRep G k} (f : X ⟶ Y) (a : G.envelopingAlgebra k) (v : X.V) :
    f.1 (X.ρ a v) = Y.ρ a (f.1 v) :=
  f.2.apply a v

/-- Every equivariant linear map is a morphism, and only one. -/
theorem exists_unique_hom {X Y : ClassicalRep G k} (g : X.V →ₗ[k] Y.V)
    (hg : ∀ a v, g (X.ρ a v) = Y.ρ a (g v)) : ∃! f : X ⟶ Y, f.1 = g :=
  ⟨⟨g, fun a => LinearMap.ext (hg a)⟩, rfl, fun _ h => ClassicalRep.hom_ext h⟩

/-- The trivial action on a vector space of any dimension gives an object. -/
theorem exists_trivial_object (ι' : Type u) :
    ∃ X : ClassicalRep G k, Nonempty (X.V ≃ₗ[k] (ι' →₀ k)) ∧
      ∀ a v, X.ρ a v = Coalgebra.counit (R := k) a • v := by
  let ρ : G.envelopingAlgebra k →ₐ[k] Module.End k (ι' →₀ k) :=
    (Algebra.ofId k _).comp (Bialgebra.counitAlgHom k (G.envelopingAlgebra k))
  have hρ : ∀ a v, ρ a v = Coalgebra.counit (R := k) a • v := fun a v => by
    rw [AlgHom.comp_apply, Algebra.ofId_apply, Module.algebraMap_end_apply]
    rfl
  refine ⟨⟨ι' →₀ k, ρ, fun v => ⟨Submodule.span k {v}, Submodule.mem_span_singleton_self v,
    inferInstance, fun a w hw => hρ a w ▸ Submodule.smul_mem _ _ hw⟩,
    top_le_iff.1 (le_iSup_of_le 0 fun v _ => mem_weightSpace.2 fun μ => ?_)⟩,
    ⟨LinearEquiv.refl k _⟩, hρ⟩
  rw [hρ, counit_ι, map_zero, Int.cast_zero, zero_smul]

end General

/-! ### `SL₂` -/

/-- The defining module of `SL₂` is an object, with weights outside the root lattice. -/
theorem sl2Std_object :
    ∃ (X : ClassicalRep sl2 ℂ) (e : (Fin 2 → ℂ) ≃ₗ[ℂ] X.V),
      ∀ a v, e (sl2StdRep ℂ a v) = X.ρ a (e v) :=
  ⟨ClassicalRep.sl2Std ℂ, LinearEquiv.refl ℂ _, fun _ _ => rfl⟩

/-- The first basis vector of the defining module has weight `1`. -/
theorem sl2Std_weight_one :
    Pi.single (0 : Fin 2) (1 : ℂ) ∈ (ClassicalRep.sl2Std ℂ).weight (1 : ℤ) :=
  single_zero_mem_weightSpace_sl2StdRep ℂ

/-- In every copy of the defining module the two basis vectors have the weights `1` and `-1`. -/
theorem sl2Std_weights :
    ∀ (X : ClassicalRep sl2 ℂ) (e : (Fin 2 → ℂ) ≃ₗ[ℂ] X.V),
      (∀ a v, e (sl2StdRep ℂ a v) = X.ρ a (e v)) →
        e (Pi.single (0 : Fin 2) (1 : ℂ)) ∈ X.weight (1 : ℤ) ∧
          e (Pi.single (1 : Fin 2) (1 : ℂ)) ∈ X.weight (-1 : ℤ) := fun X e he =>
  ⟨mem_weightSpace.2 fun μ => by rw [← he, sl2StdRep_h_single_zero, map_smul],
    mem_weightSpace.2 fun μ => by rw [← he, sl2StdRep_h_single_one, map_smul]⟩

/-- The element `h` of the simple coroot multiplies the first basis vector by `1` and `e` sends
the second to the first. -/
theorem sl2Std_values :
    (ClassicalRep.sl2Std ℂ).ρ (ι sl2 ℂ (lieAlgebra.h sl2 ℂ (sl2.coroot 0)))
        (Pi.single (0 : Fin 2) (1 : ℂ)) = Pi.single (0 : Fin 2) (1 : ℂ) ∧
      (ClassicalRep.sl2Std ℂ).ρ (ι sl2 ℂ (lieAlgebra.e sl2 ℂ 0))
        (Pi.single (1 : Fin 2) (1 : ℂ)) = Pi.single (0 : Fin 2) (1 : ℂ) := by
  refine ⟨?_, sl2StdRep_e_single_one ℂ 0⟩
  refine (mem_weightSpace.1 (single_zero_mem_weightSpace_sl2StdRep ℂ) _).trans ?_
  rw [show sl2.coroot 0 (1 : ℤ) = 1 from rfl, Int.cast_one, one_smul]

/-- The Verma module of highest weight `0` is spanned by vectors of integral weights. -/
theorem verma_iSup_weightSpace : ⨆ x, weightSpace sl2 ℂ (vermaRep ℂ) x = ⊤ :=
  iSup_weightSpace_vermaRep ℂ

/-- The Verma module of highest weight `0` is not an object of `Rep(SL₂)`. -/
theorem verma_not_object :
    ¬ ∃ (X : ClassicalRep sl2 ℂ) (e : (ℕ →₀ ℂ) ≃ₗ[ℂ] X.V),
      ∀ a v, e (vermaRep ℂ a v) = X.ρ a (e v) :=
  fun h => not_exists_finite_vermaRep ℂ
    (((exists_object_iff sl2 ℂ _ (vermaRep ℂ)).1 h).1 (Finsupp.single 0 1))

/-- The projection of the defining module of `SL₂` to the weight `1` is not a morphism. -/
theorem projection_not_hom :
    ¬ ∃ f : ClassicalRep.sl2Std ℂ ⟶ ClassicalRep.sl2Std ℂ,
      ∀ v : Fin 2 → ℂ, f.1 v = Pi.single (0 : Fin 2) (v 0) := by
  rintro ⟨f, hf⟩
  have h := hom_apply sl2 ℂ f (ι sl2 ℂ (lieAlgebra.e sl2 ℂ 0)) (Pi.single (1 : Fin 2) (1 : ℂ))
  rw [sl2Std_values.2, hf, hf,
    Pi.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide), Pi.single_zero] at h
  have h0 := congrFun (h.trans (map_zero _)) 0
  rw [Pi.single_eq_same, Pi.single_eq_same] at h0
  exact one_ne_zero (h0.trans rfl)

/-- In `Rep(SL₂)` a morphism commutes with the whole enveloping algebra. -/
theorem sl2_hom_commutes :
    ∀ (X Y : ClassicalRep sl2 ℂ) (f : X ⟶ Y) (a : sl2.envelopingAlgebra ℂ) (v : X.V),
      f.1 (X.ρ a v) = Y.ρ a (f.1 v) :=
  fun _ _ f a v => f.2.apply a v

/-- An idempotent endomorphism of the defining module of `SL₂` is the identity or absorbs every
composite: the module is simple, so the morphisms see `e` and `f`, not only the weights. -/
theorem sl2Std_idempotent :
    ∀ (X : ClassicalRep sl2 ℂ) (e : (Fin 2 → ℂ) ≃ₗ[ℂ] X.V),
      (∀ a v, e (sl2StdRep ℂ a v) = X.ρ a (e v)) →
        ∀ f : X ⟶ X, f ≫ f = f → f = 𝟙 X ∨ ∀ g : X ⟶ X, g ≫ f = f := by
  intro X e he f hf
  let F : (Fin 2 → ℂ) →ₗ[ℂ] Fin 2 → ℂ := e.symm.toLinearMap ∘ₗ f.1 ∘ₗ e.toLinearMap
  have hF : ∀ a v, F (sl2StdRep ℂ a v) = sl2StdRep ℂ a (F v) := fun a v => e.injective (by
    simp only [F, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, he,
      f.2.apply])
  have hs : ∀ w, e (F w) = f.1 (e w) := fun w => by
    simp only [F, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  have hfv : sl2StdRep ℂ (ι sl2 ℂ (lieAlgebra.f sl2 ℂ 0)) (Pi.single (0 : Fin 2) (1 : ℂ)) =
      Pi.single (1 : Fin 2) (1 : ℂ) := by
    rw [sl2StdRep_ι, lieAlgebra.sl2Rep_f]
    ext j
    fin_cases j <;> simp
  have he0 : sl2StdRep ℂ (ι sl2 ℂ (lieAlgebra.e sl2 ℂ 0)) (Pi.single (0 : Fin 2) (1 : ℂ)) = 0 := by
    rw [sl2StdRep_ι, lieAlgebra.sl2Rep_e]
    ext j
    fin_cases j <;> simp
  set c : ℂ := F (Pi.single (0 : Fin 2) (1 : ℂ)) 0 with hc
  have h0 : F (Pi.single (0 : Fin 2) (1 : ℂ)) = c • Pi.single (0 : Fin 2) (1 : ℂ) := by
    have h := hF (ι sl2 ℂ (lieAlgebra.e sl2 ℂ 0)) (Pi.single (0 : Fin 2) (1 : ℂ))
    rw [he0, map_zero, sl2StdRep_ι, lieAlgebra.sl2Rep_e] at h
    have h' := congrFun h 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h'
    ext j
    fin_cases j
    · simp [hc]
    · simp [← h']
  have h1 : F (Pi.single (1 : Fin 2) (1 : ℂ)) = c • Pi.single (1 : Fin 2) (1 : ℂ) := by
    rw [← hfv, hF, h0, map_smul]
  have hall : F = c • LinearMap.id := (Pi.basisFun ℂ (Fin 2)).ext fun j => by
    rw [Pi.basisFun_apply]
    fin_cases j
    · exact h0
    · exact h1
  have hfc : ∀ v, f.1 v = c • v := fun v => by
    rw [← e.apply_symm_apply v, ← hs, hall, LinearMap.smul_apply, LinearMap.id_apply, map_smul]
  have hcc : c * c = c := by
    have h := congrArg (fun g : X ⟶ X => g.1 (e (Pi.single (0 : Fin 2) (1 : ℂ)))) hf
    change f.1 (f.1 _) = f.1 _ at h
    rw [hfc, hfc, smul_smul, ← map_smul, ← map_smul] at h
    simpa using congrFun (e.injective h) 0
  rcases eq_or_ne c 0 with h | h
  · refine Or.inr fun g => ClassicalRep.hom_ext (LinearMap.ext fun v => ?_)
    change f.1 (g.1 v) = f.1 v
    rw [hfc, hfc, h, zero_smul, zero_smul]
  · refine Or.inl (ClassicalRep.hom_ext (LinearMap.ext fun v => ?_))
    rw [hfc, mul_left_cancel₀ h (hcc.trans (mul_one c).symm), one_smul]
    rfl

/-! ### Tori -/

/-- Every weight of a torus gives a one-dimensional object of that weight. -/
theorem torusChar_weight (x : ℤ) (v : (ClassicalRep.torusChar ℂ x).V) :
    v ∈ (ClassicalRep.torusChar ℂ x).weight x :=
  mem_weightSpace.2 fun μ => torusRep_h ℂ _ μ v

/-- The half-integral character of the Cartan subalgebra of `GL₁` gives no object: its weight is
not in the lattice. -/
theorem halfWeight_not_object :
    ¬ ∃ (X : ClassicalRep (torus ℤ) ℂ) (e : ℂ ≃ₗ[ℂ] X.V), ∀ a v,
      e (torusRep ℂ (AddMonoidHom.mk' (fun μ : ℤ →+ ℤ => (μ 1 : ℂ) / 2)
        fun μ ν => by simp [add_div]) a v) = X.ρ a (e v) := by
  intro h
  have hspan := ((exists_object_iff (torus ℤ) ℂ _ _).1 h).2
  have hsub : {v : ℂ | ∃ x : ℤ, ∀ μ : ℤ →+ ℤ,
      torusRep ℂ (AddMonoidHom.mk' (fun μ : ℤ →+ ℤ => (μ 1 : ℂ) / 2)
        fun μ ν => by simp [add_div]) (ι (torus ℤ) ℂ (lieAlgebra.h (torus ℤ) ℂ μ)) v =
        (μ x : ℂ) • v} ⊆ {0} := by
    rintro v ⟨x, hx⟩
    have h1 := hx (AddMonoidHom.id ℤ)
    rw [torusRep_h, AddMonoidHom.mk'_apply, AddMonoidHom.id_apply, AddMonoidHom.id_apply,
      Int.cast_one, smul_eq_mul] at h1
    have h2 : ((1 : ℂ) - 2 * (x : ℂ)) * v = 0 := by linear_combination 2 * h1
    refine (mul_eq_zero.1 h2).resolve_left fun h3 => ?_
    have h4 : ((1 - 2 * x : ℤ) : ℂ) = 0 := by push_cast; exact h3
    have h5 := Int.cast_eq_zero.1 h4
    omega
  have h0 := hspan.ge.trans (Submodule.span_mono hsub)
  rw [Submodule.span_zero_singleton] at h0
  exact one_ne_zero ((Submodule.mem_bot ℂ).1 (h0 (Submodule.mem_top (x := (1 : ℂ)))))

/-- A torus acts by diagonalisable maps: the representation of the Lie algebra of `GL₁` on `ℂ²` in
which `h_μ` acts as `μ 1` times the nilpotent map `(a, b) ↦ (b, 0)` gives no object. -/
theorem exists_jordanBlock_not_object :
    ∃ ρ : (torus ℤ).envelopingAlgebra ℂ →ₐ[ℂ] Module.End ℂ (Fin 2 → ℂ),
      (∀ (μ : ℤ →+ ℤ) (v : Fin 2 → ℂ),
        ρ (ι (torus ℤ) ℂ (lieAlgebra.h (torus ℤ) ℂ μ)) v = (μ 1 : ℂ) • ![v 1, 0]) ∧
      ¬ ∃ (X : ClassicalRep (torus ℤ) ℂ) (e : (Fin 2 → ℂ) ≃ₗ[ℂ] X.V),
        ∀ a v, e (ρ a v) = X.ρ a (e v) := by
  let N : Module.End ℂ (Fin 2 → ℂ) := (LinearMap.single ℂ _ 0).comp (LinearMap.proj 1)
  let φ : (torus ℤ).lieAlgebra ℂ →ₗ⁅ℂ⁆ Module.End ℂ (Fin 2 → ℂ) := lieAlgebra.lift (torus ℤ)
    (AddMonoidHom.mk' (fun μ : ℤ →+ ℤ => (μ 1 : ℂ) • N) fun μ ν => by simp [add_smul])
    Fin.elim0 Fin.elim0
    (fun μ ν => by simp [LieRing.of_associative_ring_bracket, smul_smul, mul_comm])
    (fun _ i => i.elim0) (fun _ i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0)
  have hN : ∀ (μ : ℤ →+ ℤ) (v : Fin 2 → ℂ),
      lift (torus ℤ) ℂ φ (ι (torus ℤ) ℂ (lieAlgebra.h (torus ℤ) ℂ μ)) v =
        (μ 1 : ℂ) • ![v 1, 0] := fun μ v => by
    rw [lift_ι, lieAlgebra.lift_h]
    ext j
    fin_cases j <;> simp [N]
  refine ⟨lift (torus ℤ) ℂ φ, hN, fun h => ?_⟩
  have hspan := ((exists_object_iff (torus ℤ) ℂ _ _).1 h).2
  have hle : (⊤ : Submodule ℂ (Fin 2 → ℂ)) ≤ LinearMap.ker (LinearMap.proj 1) := by
    refine hspan.ge.trans (Submodule.span_le.2 ?_)
    rintro v ⟨x, hx⟩
    have h1 := hN (AddMonoidHom.id ℤ) v ▸ hx (AddMonoidHom.id ℤ)
    have h2 : v 1 = x * v 0 := by simpa using congrFun h1 0
    have h3 : (x : ℂ) * v 1 = 0 := by simpa using (congrFun h1 1).symm
    rcases mul_eq_zero.1 h3 with h | h
    · simpa [h] using h2
    · exact h
  simpa using hle (Submodule.mem_top (x := Pi.single (1 : Fin 2) (1 : ℂ)))

end QuantumGroup.ClassicalRepSanity

end
